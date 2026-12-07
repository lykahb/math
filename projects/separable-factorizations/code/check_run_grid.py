"""Check run-grid lifting, cell contraction, and the first boundary counts."""
from itertools import permutations
import json
from math import comb
from pathlib import Path
import random

from run_grid import guaranteed_middle, run_core, run_indices, transposition
from verify_obstruction import verify_middle


def check(p, boundary):
    inverse = [0]*len(p)
    for i, x in enumerate(p, 1):
        inverse[x-1] = i
    r = 1 + max(run_indices(p))
    c = 1 + max(run_indices(inverse))
    a, b = sorted((r, c))
    guaranteed = a <= 2 or (a == 3 and b <= 7) or a == b == 4
    witness = guaranteed_middle(p, boundary)
    if (witness is not None) != guaranteed:
        raise AssertionError((p, r, c, witness))
    core, blocks = run_core(p)
    if len(core) > r*c or [x for z in core for x in blocks[z-1]] != list(p):
        raise AssertionError((p, core))
    if witness is not None and not verify_middle(p, witness):
        raise AssertionError((p, witness))
    return int(guaranteed)


def bounded_extensions(words, rows, cols):
    result = set()
    for word in words:
        n = len(word)
        for value in range(1, n + 2):
            lifted = tuple(x + (x >= value) for x in word)
            for i in range(n + 1):
                child = lifted[:i] + (value,) + lifted[i:]
                if max(run_indices(child)) >= rows:
                    continue
                inverse = [0] * (n + 1)
                for pos, x in enumerate(child, 1):
                    inverse[x - 1] = pos
                if max(run_indices(inverse)) < cols:
                    result.add(child)
    return result


def check_boundary_counts(rows, cols, certificate):
    core = tuple(certificate['obstruction'])
    assert core == tuple(x - 1 for x in transposition(rows, cols)[1:-1])
    words = {core}
    counts = []
    for extra in range(3):
        if extra:
            words = bounded_extensions(words, rows, cols)
        expected = comb(len(core) + extra + 1, rows * cols - 1)
        if len(words) != expected:
            raise AssertionError((rows, cols, extra, len(words), expected))
        counts.append(len(words))
    return counts


if __name__ == '__main__':
    data_dir = Path(__file__).resolve().parents[1] / 'data'
    boundary = json.loads((data_dir / 'run-grid.json').read_text())
    print('length\ttested\tguaranteed_witnesses')
    for n in range(1, 9):
        yes = tested = 0
        for p in permutations(range(1, n+1)):
            yes += check(p, boundary)
            tested += 1
        print(n, tested, yes, sep='\t')
    rng = random.Random(3744)
    for r, c in ((2, 31), (31, 2), (3, 7), (7, 3), (4, 4), (3, 8), (4, 5)):
        for _ in range(24):
            # Arbitrary occupancy and increasing inflation within each cell.
            cells = [[[] for _ in range(c)] for _ in range(r)]
            value = 1
            for j in range(c):
                for i in range(r):
                    size = rng.randrange(4)
                    cells[i][j].extend(range(value, value+size))
                    value += size
            check([x for row in cells for cell in row for x in cell], boundary)
    print('# passed 168 seeded sparse/inflated rectangles')
    for r, c, name in [(3, 8, 'obstruction-22.json'), (4, 5, 'obstruction-18-mod19.json')]:
        certificate = json.loads((data_dir / name).read_text())
        counts = check_boundary_counts(r, c, certificate)
        print(f'# {r}x{c} distinct capped extensions by 0, 1, 2 points: {counts}')
