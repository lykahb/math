"""Compare forced cuts with a global oracle that never partitions a middle word."""
from collections import Counter
from itertools import combinations, permutations, product

from separator_search import SeparatorSearch, Span, Task


def avoids_forbidden(word):
    for a, b, c, d in combinations(word, 4):
        if c < a < d < b or b < d < a < c:
            return False
    return True


def global_certificates(target):
    """List every legitimate middle and all spans it realizes on either side."""
    n = len(target)
    identity = tuple(range(1, n + 1))
    for middle in permutations(identity):
        rank = {x: i for i, x in enumerate(middle)}
        words = [tuple(rank[x] for x in order) for order in (identity, target)]
        if all(avoids_forbidden(word) for word in words):
            spans = set()
            for side, word in enumerate(words):
                for lo in range(n):
                    for hi in range(lo + 1, n + 1):
                        block = word[lo:hi]
                        if max(block) - min(block) + 1 == len(block):
                            spans.add((side, Span(lo, min(block), len(block))))
            yield spans


def refine(tasks, side, span):
    for i, task in enumerate(tasks):
        if task.side == side:
            for cut, replacement in task.cuts():
                if cut == span:
                    return tasks[:i] + replacement + tasks[i+1:]
    raise AssertionError(('missing legal cut', tasks, side, span))


def audit():
    n = 4
    root = Span(0, 0, n)
    initial = (Task(0, root), Task(1, root))
    spans = [Span(o, m, k) for k in range(1, n)
             for o in range(n-k+1) for m in range(n-k+1)]
    counts = Counter()
    parts = [(((0, a), (1, b)),
              refine(refine(initial, 0, a), 1, b)) for a, b in product(spans, repeat=2)]
    # Both roots own only holes. Cut inside a previously detached block as well.
    extra = [(side, Span(o, m, 2)) for side in (0, 1) for o, m in ((0, 2), (2, 0))]
    extra.append((0, Span(0, 3, 1)))
    tasks = initial
    for side, span in extra:
        tasks = refine(tasks, side, span)
    parts.append((tuple(extra), tasks))
    for target in permutations(range(1, n+1)):
        solver = SeparatorSearch(target, leaf_limit=1)
        certificates = list(global_certificates(target))
        for required, tasks in parts:
            expected = any(all(cut in cert for cut in required) for cert in certificates)
            if solver.decide(tasks) != expected:
                raise AssertionError((target, required, expected))
            counts[len(required), expected] += 1
    print('cuts\tfeasible\tinfeasible')
    for size in sorted({size for size, _ in counts}):
        print(size, counts[size, True], counts[size, False], sep='\t')


if __name__ == '__main__':
    audit()
