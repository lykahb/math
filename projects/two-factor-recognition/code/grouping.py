"""Find a two-round witness with a fixed binary or ternary first grouping."""
import argparse
import json
from itertools import accumulate


def clades(tree, n):
    """Return inclusive value intervals. The leaves must spell 1,...,n."""
    next_leaf = 1
    groups = []
    def walk(node):
        nonlocal next_leaf
        start = next_leaf
        if isinstance(node, int) and not isinstance(node, bool):
            if node != next_leaf:
                raise ValueError('Leaves in the input grouping must spell 1,...,n')
            next_leaf += 1
        else:
            if not isinstance(node, (tuple, list)) or len(node) not in (2, 3):
                raise ValueError('Each group must have two or three children')
            for child in node:
                walk(child)
            groups.append((start, next_leaf - 1))
    walk(tree)
    if next_leaf != n + 1:
        raise ValueError('Tree and target differ in size')
    return groups


def fixed_grouping(target, tree):
    """Return a feasible middle order, or None, allowing any child order in tree."""
    n = len(target)
    if n == 0 or sorted(target) != list(range(1, n+1)):
        raise ValueError('Expected a nonempty permutation of 1,...,n')
    prefixes = [(lo, hi, [0, *accumulate(lo <= x <= hi for x in target)])
                for lo, hi in clades(tree, n)]
    # A state (first,last) stores one pair of child states, with their intervals.
    table = {(i, i+1): {(x, x): None} for i, x in enumerate(target)}
    for size in range(2, n+1):
        for i in range(n-size+1):
            j = i + size
            records = {}
            for k in range(i+1, j):
                left, right = table[i, k], table[k, j]
                if not left or not right:
                    continue
                low, high = 1, n
                for lo, hi, p in prefixes:
                    if p[i] < p[k] < p[j]:
                        low = max(low, lo)
                        high = min(high, hi)
                if low > high:
                    continue
                # Reversal preserves feasibility. Only one joining endpoint
                # is needed per exterior endpoint on each side of the split.
                ends = {a: b for a, b in left if low <= b <= high}
                starts = {d: c for c, d in right if low <= c <= high}
                for a, b in ends.items():
                    for d, c in starts.items():
                        records.setdefault((a, d), ((i, k, a, b), (k, j, c, d)))
                        records.setdefault((d, a), ((k, j, d, c), (i, k, b, a)))
            table[i, j] = records

    if not table[0, n]:
        return None
    endpoints = next(iter(table[0, n]))
    pending = [(0, n, *endpoints)]
    middle = []
    while pending:
        i, j, a, b = pending.pop()
        children = table[i, j][a, b]
        if children is None:
            middle.append(a)
        else:
            left, right = children
            pending.extend((right, left))
    return middle


def grouped_shapes(first, size):
    """Stream a cover of binary groupings with ternary nodes and two-leaf cherries."""
    if size == 1:
        yield first
    elif size == 2:
        yield (first, first + 1)
    else:
        for a in range(1, size-1):
            for b in range(1, size-a):
                for left in grouped_shapes(first, a):
                    for middle in grouped_shapes(first+a, b):
                        for right in grouped_shapes(first+a+b, size-a-b):
                            yield (left, middle, right)


def cover_search(target):
    for tree in grouped_shapes(1, len(target)):
        middle = fixed_grouping(target, tree)
        if middle is not None:
            return tree, middle
    return None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target', type=int, nargs='+')
    parser.add_argument('--tree', type=json.loads, help='nested JSON pairs or triples')
    args = parser.parse_args()
    if sorted(args.target) != list(range(1, len(args.target)+1)):
        parser.error('Expected a permutation of 1,...,n')
    if args.tree is None:
        answer = cover_search(args.target)
    else:
        middle = fixed_grouping(args.target, args.tree)
        answer = (args.tree, middle) if middle is not None else None
    print(json.dumps(answer))
