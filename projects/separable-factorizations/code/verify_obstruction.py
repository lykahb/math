"""Independent verifier using total-order clauses and bit-parallel DPLL."""
import argparse
from itertools import combinations
import json
from pathlib import Path


def precedes(a, b, variables):
    return variables[a, b] if a < b else -variables[b, a]


def clauses_for(target):
    identity = list(range(1, len(target) + 1))
    variables = {pair: i for i, pair in enumerate(combinations(identity, 2), start=1)}
    def before(a, b):
        return precedes(a, b, variables)
    clauses = set()
    for a, b, c in combinations(identity, 3):
        cycle = (before(a, b), before(b, c), before(c, a))
        clauses.add(tuple(sorted(cycle)))
        clauses.add(tuple(sorted(-v for v in cycle)))
    for order in (identity, target):
        for a, b, c, d in combinations(order, 4):
            for x, y, z, w in ((b, d, a, c), (c, a, d, b)):
                clauses.add(tuple(sorted((-before(x, y), -before(y, z), -before(z, w)))))
    return sorted(clauses), len(variables)


def satisfiable(clauses, nvars):
    # Each bit names a clause. Track unsatisfied clauses by remaining length.
    if not clauses:
        return True, 0
    occurrences = {lit: 0 for i in range(1, nvars + 1) for lit in (i, -i)}
    for index, clause in enumerate(clauses):
        for lit in clause:
            occurrences[lit] |= 1 << index
    nodes = 0

    def search(ones, twos, threes, assigned, literal):
        nonlocal nodes
        nodes += 1
        while True:
            positive, negative = occurrences[literal], occurrences[-literal]
            assigned |= 1 << abs(literal)
            if ones & negative:
                return False
            ones = (ones & ~positive) | (twos & negative)
            twos = (twos & ~(positive | negative)) | (threes & negative)
            threes &= ~(positive | negative)
            if not ones:
                break
            clause = clauses[(ones & -ones).bit_length() - 1]
            literal = next(lit for lit in clause if not assigned >> abs(lit) & 1)
        active = twos or threes
        if not active:
            return True
        clause = clauses[(active & -active).bit_length() - 1]
        literal = next(lit for lit in clause if not assigned >> abs(lit) & 1)
        return (search(ones, twos, threes, assigned, literal) or
                search(ones, twos, threes, assigned, -literal))

    # Reversing a feasible middle order preserves separability on both sides.
    return search(0, 0, (1 << len(clauses)) - 1, 0, 1), nodes


def separable(word):
    if len(word) <= 1:
        return True
    for cut in range(1, len(word)):
        left, right = word[:cut], word[cut:]
        if max(left) < min(right) or min(left) > max(right):
            return separable(left) and separable(right)
    return False


def verify_middle(target, middle):
    ranks = {v: r for r, v in enumerate(target)}
    return (sorted(middle) == sorted(target) and separable(middle) and
            separable([ranks[v] for v in middle]))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('record', type=Path)
    args = parser.parse_args()
    data = json.loads(args.record.read_text())
    p = data['obstruction']
    mids = data['deletion_intermediates']
    if len(mids) != len(p) or sorted(p) != list(range(1, len(p)+1)):
        raise ValueError('Malformed certificate')
    for i, middle in enumerate(mids):
        child = [v - (v > p[i]) for j, v in enumerate(p) if j != i]
        if not verify_middle(child, middle):
            raise ValueError(f'Invalid witness for deletion at index {i}')
    clauses, nvars = clauses_for(p)
    exists, nodes = satisfiable(clauses, nvars)
    if exists:
        raise ValueError('Whole permutation has a two-round construction')
    print(f'{len(p)} deletion witnesses valid; full order UNSAT '
          f'({nvars} variables, {len(clauses)} clauses, {nodes} search calls).')
