"""Test every small permutation or one per symmetry orbit of simple permutations."""
import argparse
from itertools import islice, permutations
from pathlib import Path
import subprocess
import sys

from obstruction import solve
from verify_obstruction import verify_middle


def simple_representatives(binary, n):
    with subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as p:
        p.stdin.write(f'{n}\n')
        p.stdin.close()
        for line in p.stdout:
            yield tuple(map(int, line.split()))
        if p.wait():
            raise RuntimeError('Representative generator failed')


def census(binary, min_n, max_n, representatives):
    print('length\ttested\tinside\toutside')
    for n in range(min_n, max_n + 1):
        targets = (simple_representatives(representatives, n) if representatives
                   else permutations(range(1, n + 1)))
        inside = outside = 0
        while batch := list(islice(targets, 4096)):
            for target, (middle, _) in zip(batch, solve(binary, batch), strict=True):
                if middle is None:
                    outside += 1
                    print("outside:", *target, file=sys.stderr)
                elif verify_middle(target, middle):
                    inside += 1
                else:
                    raise ValueError(f'Invalid witness for {target}')
        print(n, inside + outside, inside, outside, sep='\t', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('max_n', type=int)
    parser.add_argument('--min-n', type=int, default=1)
    parser.add_argument('--representatives', type=Path)
    args = parser.parse_args()
    census(args.binary.resolve(), args.min_n, args.max_n, args.representatives)
