"""Exact two-round decision by separating two unknown interval trees.

The native solver is generally faster in practice. This implementation exposes
the separator recursion and its small exhaustive subproblem solver.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from math import isqrt

from verify_obstruction import clauses_for, satisfiable, separable


@dataclass(frozen=True, order=True)
class Span:
    outer: int
    middle: int
    size: int


@dataclass(frozen=True)
class Task:
    side: int
    root: Span
    holes: tuple = ()

    def free(self, axis):
        start = getattr(self.root, axis)
        slots = set(range(start, start + self.root.size))
        for h in self.holes:
            first = getattr(h, axis)
            slots.difference_update(range(first, first + h.size))
        return sorted(slots)

    def weight(self):
        ordinary = self.root.size - sum(h.size for h in self.holes)
        return 2*ordinary + len(self.holes) - 1

    def cuts(self):
        root = self.root
        # Endpoints may coincide with the edges of existing holes but never
        # lie strictly inside one. Match which holes are enclosed on both axes.
        def boundaries(axis):
            start = getattr(root, axis)
            edges = set(range(start, start+root.size+1))
            for h in self.holes:
                first = getattr(h, axis)
                edges.difference_update(range(first+1, first+h.size))
            return edges
        outer = sorted(boundaries('outer'))
        middle = boundaries('middle')
        for lo, hi in combinations(outer, 2):
            size = hi - lo
            if size == root.size:
                continue
            inside = tuple(h for h in self.holes if lo <= h.outer < hi)
            outside = tuple(h for h in self.holes if h not in inside)
            for m in sorted(middle):
                if m+size not in middle:
                    continue
                cut = Span(lo, m, size)
                if cut in inside:
                    continue
                if any(not m <= h.middle < m+size for h in inside):
                    continue
                if any(m <= h.middle < m+size for h in outside):
                    continue
                yield cut, (Task(self.side, root, outside+(cut,)),
                            Task(self.side, cut, inside))


class SeparatorSearch:
    def __init__(self, target, leaf_limit=6):
        n = len(target)
        identity = tuple(range(1, n+1))
        if not n or tuple(sorted(target)) != identity:
            raise ValueError('Expected a nonempty permutation of 1,...,n')
        if leaf_limit < 0:
            raise ValueError('The leaf limit must be nonnegative')
        self.orders = (identity, tuple(target))
        self.leaf_limit = leaf_limit
        self.splits = 0

    def labels(self, task):
        order = self.orders[task.side]
        return [order[i] for i in task.free('outer')]

    def compatible_cells(self, tasks):
        # The free symbols and positions both have an owner on each side.
        # Every solution matches symbols to positions with the same owner pair.
        labels = [{}, {}]
        slots = [{}, {}]
        for i, t in enumerate(tasks):
            if not separable([h.middle for h in sorted(t.holes)]):
                return False
            labels[t.side].update((x, i) for x in self.labels(t))
            slots[t.side].update((m, i) for m in t.free('middle'))
        def counts(owners):
            left, right = owners
            if left.keys() != right.keys():
                return None
            return Counter((a, right[x]) for x, a in left.items())
        by_label = counts(labels)
        return by_label is not None and by_label == counts(slots)

    def components(self, tasks):
        owners = {}
        neighbors = [set() for _ in tasks]
        for i, task in enumerate(tasks):
            for x in self.labels(task):
                if x in owners:
                    j = owners[x]
                    neighbors[i].add(j)
                    neighbors[j].add(i)
                else:
                    owners[x] = i
        parts = []
        unseen = set(range(len(tasks)))
        while unseen:
            pending = [unseen.pop()]
            indices = []
            while pending:
                i = pending.pop()
                indices.append(i)
                new = neighbors[i] & unseen
                unseen.difference_update(new)
                pending.extend(new)
            parts.append(tuple(tasks[i] for i in indices))
        return parts

    def direct(self, tasks, domains):
        # Once ordinary letters have positions, each hole is a single token
        # with a prescribed position. Test the resulting relative order.
        assigned = {}
        def local_ok(task):
            order = self.orders[task.side]
            tokens = [(i, assigned[order[i]]) for i in task.free('outer')]
            tokens.extend((h.outer, h.middle) for h in task.holes)
            return separable([m for _, m in sorted(tokens)])

        letters = sorted(domains, key=lambda x: len(domains[x]))
        def place(i, occupied):
            if i == len(letters):
                return all(local_ok(t) for t in tasks)
            x = letters[i]
            for m in domains[x] - occupied:
                assigned[x] = m
                if place(i+1, occupied | {m}):
                    return True
            return False
        return place(0, set())

    def decide(self, tasks):
        domains = {}
        for t in tasks:
            slots = set(t.free('middle'))
            for x in self.labels(t):
                domains[x] = slots if x not in domains else domains[x] & slots
        if any(not options for options in domains.values()):
            return False
        weight = sum(t.weight() for t in tasks)
        if (weight <= 6 or len(domains) <= self.leaf_limit or
                all(len(d) == 1 for d in domains.values())):
            return self.direct(tasks, domains)
        # 6 * ceil(sqrt(8N)) bounds the number of tree edges incident to
        # a planar separator together with the mates of its leaf vertices.
        budget = 6*(isqrt(8*weight)+1)

        def search(current, previous, remaining):
            if not self.compatible_cells(current):
                return False
            parts = self.components(current)
            if all(3*sum(t.weight() for t in part) <= 2*weight for part in parts):
                self.splits += 1
                return all(self.decide(part) for part in parts)
            if remaining == 0:
                return False
            for i, t in enumerate(current):
                for cut, replacement in t.cuts():
                    key = (t.side, cut.outer, -cut.size, cut.middle)
                    if previous is None or key > previous:
                        if search(current[:i] + replacement + current[i+1:], key, remaining-1):
                            return True
            return False
        return search(tuple(tasks), None, budget)

    def run(self):
        n = len(self.orders[0])
        root = Span(0, 0, n)
        return self.decide((Task(0, root), Task(1, root)))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target', nargs='+', type=int)
    parser.add_argument('--force-cuts', action='store_true',
                        help='exercise the separator recursion even on small inputs')
    args = parser.parse_args()
    solver = SeparatorSearch(args.target, leaf_limit=1 if args.force_cuts else 6)
    if len(args.target) <= 22 and not args.force_cuts:
        # A fixed-size shortcut leaves the asymptotic bound unchanged.
        result, _ = satisfiable(*clauses_for(args.target))
        print('YES' if result else 'NO', '(small-input Boolean solver)')
    else:
        print('YES' if solver.run() else 'NO', f'({solver.splits} balanced splits tried)')
