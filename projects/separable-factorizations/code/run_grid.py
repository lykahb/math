"""Rectangular run bounds, their four boundary cases, and lifted witnesses."""
import argparse
import json
from pathlib import Path

from obstruction import solve
from verify_obstruction import clauses_for, satisfiable, verify_middle


def transposition(rows, cols):
    return [j*rows + i+1 for i in range(rows) for j in range(cols)]


def boundary_records(binary):
    cases = []
    for r, c in [(3, 7), (4, 4), (3, 8), (4, 5)]:
        p = transposition(r, c)
        middle, nodes = solve(binary, [p])[0]
        exists, calls = satisfiable(*clauses_for(p))
        if exists != (middle is not None) or (exists and not verify_middle(p, middle)):
            raise AssertionError((r, c, middle, exists))
        cases.append(dict(rows=r, columns=c, middle=middle,
                          witness_search_nodes=nodes, boolean_search_calls=calls))
    return cases


def run_indices(order):
    index = 0
    previous = 0
    for value in order:
        if value < previous:
            index += 1
        yield index
        previous = value


def run_core(p):
    """Collapse maximal increasing consecutive-value blocks in linear time."""
    n = len(p)
    seen = [False]*(n+1)
    blocks = []
    previous = 0
    for x in p:
        if x < 1 or x > n or seen[x]:
            raise ValueError('Expected a permutation of 1,...,n')
        seen[x] = True
        if not blocks or x != previous+1:
            blocks.append([])
        blocks[-1].append(x)
        previous = x
    if not blocks:
        raise ValueError('Expected a nonempty permutation')
    starts = {block[0]: block for block in blocks}
    ordered = [starts[x] for x in range(1, n+1) if x in starts]
    ranks = {block[0]: i for i, block in enumerate(ordered, start=1)}
    return [ranks[block[0]] for block in blocks], ordered


def guaranteed_middle(p, boundary):
    """Return a witness when guaranteed by the two run counts; else None."""
    n = len(p)
    if not n:
        raise ValueError('Expected a nonempty permutation of 1,...,n')
    inverse = [0]*n
    for i, x in enumerate(p, 1):
        if x < 1 or x > n or inverse[x-1]:
            raise ValueError('Expected a permutation of 1,...,n')
        inverse[x-1] = i
    row = list(run_indices(p))
    col = list(run_indices(inverse))
    r, c = row[-1]+1, col[-1]+1

    if r <= 2 or c <= 2:
        groups = [[], []]
        for i, x in enumerate(p):
            color = row[i] if r <= 2 else col[x-1]
            groups[color].append(x)
        return groups[0] + groups[1][::-1]

    for case in boundary:
        R, C, middle = case['rows'], case['columns'], case['middle']
        if middle is None:
            continue
        for transpose in (False, True):
            rows, cols = (C, R) if transpose else (R, C)
            if r > rows or c > cols:
                continue
            cells = [[] for _ in range(R*C)]
            for i, x in enumerate(p):
                a, b = row[i], col[x-1]
                cell = a*R+b if transpose else b*R+a
                cells[cell].append(x)
            return [x for cell in middle for x in cells[cell-1]]
    return None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_mutually_exclusive_group(required=True)
    actions.add_argument('--audit', type=Path, metavar='NATIVE_SOLVER')
    actions.add_argument('--target', type=int, nargs='+')
    actions.add_argument('--kernel', type=int, nargs='+')
    args = parser.parse_args()
    if args.audit:
        print(json.dumps(boundary_records(args.audit.resolve()), indent=2))
    elif args.kernel:
        core, blocks = run_core(args.kernel)
        print(json.dumps(dict(core=core, blocks_by_rank=blocks)))
    else:
        boundary = Path(__file__).resolve().parents[1] / 'data/run-grid.json'
        middle = guaranteed_middle(args.target, json.loads(boundary.read_text()))
        print(json.dumps(middle) if middle is not None else 'outside the guaranteed range')
