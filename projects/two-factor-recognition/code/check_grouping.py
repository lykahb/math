"""Differential checks for the fixed-grouping recognition algorithm."""
import argparse
from itertools import permutations, product
import random

from grouping import fixed_grouping, grouped_shapes
from verify_obstruction import verify_middle


def frontiers(tree):
    if isinstance(tree, int):
        return {(tree,)}
    words = set()
    for children in product(*(frontiers(child) for child in tree)):
        for order in permutations(children):
            words.add(sum(order, ()))
    return words


def random_binary(first, size, rng):
    if size == 1:
        return first
    left = rng.randrange(1, size)
    return random_binary(first, left, rng), random_binary(first+left, size-left, rng)


def check(target, tree, orders):
    witness = fixed_grouping(target, tree)
    expected = any(verify_middle(target, w) for w in orders)
    if expected != (witness is not None):
        raise AssertionError((target, tree, witness))
    if witness is not None and (tuple(witness) not in orders or not verify_middle(target, witness)):
        raise AssertionError((target, tree, witness))
    return int(expected)


def all_trees(first, size):
    if size == 1:
        yield first
    else:
        for a in range(1, size):
            for left in all_trees(first, a):
                for right in all_trees(first+a, size-a):
                    yield (left, right)


def run(max_n, trials):
    rng = random.Random(421)
    print('length\ttree_target_pairs\tfeasible\tinfeasible')
    for n in range(1, max_n+1):
        accepted = cases = 0
        for tree in dict.fromkeys((*all_trees(1, n), *grouped_shapes(1, n))):
            orders = frontiers(tree)
            for p in permutations(range(1, n+1)):
                accepted += check(p, tree, orders)
                cases += 1
        print(n, cases, accepted, cases-accepted, sep='\t', flush=True)
    for j in range(trials):
        n = 7 + j % 4
        tree = random_binary(1, n, rng)
        p = rng.sample(range(1, n+1), n)
        check(p, tree, frontiers(tree))
    print(f'# passed {trials} seeded binary-tree checks of lengths 7–10')
    tree = (1, (2, ((3, 4), ((5, 6), 7))))
    target = (6, 2, 4, 7, 1, 5, 3)
    if check(target, tree, frontiers(tree)):
        raise AssertionError('Expected a fixed-tree obstruction')
    print('# all 64 frontiers reject the recorded length-7 fixed-tree example')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-n', type=int, default=6)
    parser.add_argument('--trials', type=int, default=100)
    args = parser.parse_args()
    run(args.max_n, args.trials)
