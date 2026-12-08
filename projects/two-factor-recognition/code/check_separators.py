"""Compare separator search with direct middle-position enumeration on small cuts."""
from itertools import permutations
import random

from separator_search import SeparatorSearch, Span, Task


def audit():
    rng = random.Random(12021)
    counts = {}
    for n in (3, 4, 5):
        initial = (Task(0, Span(0, 0, n)), Task(1, Span(0, 0, n)))
        inputs = list(permutations(range(1, n+1)))
        if n == 5:
            inputs = rng.sample(inputs, 12)
        for p in inputs:
            oracle = SeparatorSearch(p, leaf_limit=n)
            solver = SeparatorSearch(p, leaf_limit=1)
            tasks = initial
            for depth in range(5):
                expected = oracle.decide(tasks)
                prior = solver.splits
                actual = solver.decide(tasks)
                if actual != expected:
                    raise AssertionError((p, tasks, expected, actual))
                key = 'accepted' if actual else 'rejected'
                if solver.splits > prior:
                    key += ' after trying a balanced split'
                counts[key] = counts.get(key, 0)+1
                options = [(i, repl) for i, t in enumerate(tasks) for _, repl in t.cuts()]
                if not options:
                    break
                i, repl = rng.choice(options)
                old_weight = sum(t.weight() for t in tasks)
                tasks = tasks[:i]+repl+tasks[i+1:]
                if sum(t.weight() for t in tasks) != old_weight:
                    raise AssertionError('Cut failed to conserve weight')
    for key in sorted(counts):
        print(f'{key}\t{counts[key]}')
    if not counts.get('rejected after trying a balanced split'):
        raise AssertionError('Missing a negative recursive check')


if __name__ == '__main__':
    audit()
