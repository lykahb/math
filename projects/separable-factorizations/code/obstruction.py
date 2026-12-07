"""Shrink a nonmember of Sep squared and save yes-witnesses for all its deletions."""
import argparse
import json
from pathlib import Path
import subprocess


def deletion(perm, i):
    removed = perm[i]
    return [v - (v > removed) for j, v in enumerate(perm) if j != i]


def solve(binary, perms):
    lines = [' '.join(map(str, p)) for p in perms]
    result = subprocess.run([binary], input='\n'.join(lines) + '\n', text=True,
                            check=True, capture_output=True)
    records = []
    for line in result.stdout.splitlines():
        _, middle, nodes = line.split('\t')
        records.append((None if middle == 'NO' else list(map(int, middle.split())), int(nodes)))
    if len(records) != len(lines):
        raise ValueError('Missing solver output')
    return records


def shrink(binary, p):
    middle, nodes = solve(binary, [p])[0]
    if middle is not None:
        raise ValueError('Input already has a two-round construction')
    original = p
    while True:
        children = [deletion(p, i) for i in range(len(p))]
        witnesses = []
        for i, child in enumerate(children):
            middle, visited = solve(binary, [child])[0]
            if middle is None:
                p, nodes = child, visited
                break
            witnesses.append(middle)
        else:
            return {'starting_permutation': original, 'obstruction': p,
                    'exhaustive_search_nodes': nodes, 'deletion_intermediates': witnesses}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('permutation', nargs='+', type=int)
    args = parser.parse_args()
    print(json.dumps(shrink(args.binary.resolve(), args.permutation), indent=2))
