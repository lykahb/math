"""Render the two-box numerator closures or check their Fox colorings."""
import argparse
from itertools import product

INK = '#202937'
ACCENT = '#00685f'
BASE = (1, -1)
FIXED = (1, 1)
PANELS = [('Trefoil', (-1, -1), '3/2'), ('Shared unknot', BASE, '1/0'),
          ('Figure-eight', (1, 1), '5/2')]


def path(d, width=4, color=INK):
    return f'<path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round"/>'


def label(x, y, words, size=20, color=INK):
    return (f'<text x="{x}" y="{y}" text-anchor="middle" font-family="Arial, sans-serif" '
            f'font-size="{size}" fill="{color}">{words}</text>')


def crossing(x, y, vertical, sign):
    # Local x increases along a twist box. Reflect in x=y for the vertical box.
    # Both paths have axis-parallel tangents where they meet adjacent crossings.
    down = 'M0 0 C20 0 24 44 44 44'
    up = 'M0 44 C20 44 24 0 44 0'
    over, under = (down, up) if sign == 1 else (up, down)
    transform = ' matrix(0 1 1 0 0 0)' if vertical else ''
    return (f'<g transform="translate({x} {y}){transform}">'
            + path(under) + '<g clip-path="url(#crossing-gap)">' + path(over, 11, 'white')
            + '</g>' + path(over) + '</g>')


def panel(title, signs, fraction):
    # Follow the four crossing-free arcs connecting the two twist boxes.
    arcs = [
        'M38 46 Q38 12 70 12 H198 Q235 12 235 39 Q235 68 208 68',
        'M38 134 Q38 168 70 168 H198 Q235 168 235 141 Q235 112 208 112',
        'M82 46 C82 18 94 68 120 68',
        'M82 134 C82 162 94 112 120 112',
    ]
    items = [path(d) for d in arcs]
    for i, sign in enumerate(signs):
        items.append(crossing(38, 46 + 44*i, True, sign))
    for i, sign in enumerate(FIXED):
        items.append(crossing(120 + 44*i, 68, False, sign))
    if signs == BASE:
        items.extend([label(25, 74, 'A', 20, ACCENT), label(25, 118, 'B', 20, ACCENT)])
    items.extend([label(135, -10, title, 24), label(135, 201, fraction, 21)])
    return '\n'.join(items)


def figure():
    items = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 920 255">',
             '<defs><clipPath id="crossing-gap"><rect x="9" y="9" width="26" height="26"/></clipPath></defs>',
             '<title>One four-crossing unknot with two marked crossing changes</title>',
             '<desc>Switch A in the central vertical twist pair for the trefoil on the left. '
             'Switch B instead for the figure-eight on the right. Gaps mark underpasses.</desc>',
             '<rect width="920" height="255" fill="white"/>']
    for offset, (title, signs, fraction) in zip((0, 325, 650), PANELS):
        items.extend([f'<g transform="translate({offset} 38)">', panel(title, signs, fraction), '</g>'])
    for x, direction, name in [(295, -1, 'A'), (625, 1, 'B')]:
        end = x + direction*28
        items.extend([label(x, 112, 'flip ' + name, 18, ACCENT),
                      path(f'M{x-direction*28} 128 H{end} m{-direction*10} -6 l{direction*10} 6 l{-direction*10} 6',
                           2.5, ACCENT)])
    return '\n'.join([*items, '</svg>'])


def colored_box(x, y, signs, prime):
    # At an underpass the strand color changes from y to 2*x-y when x is over.
    for sign in signs:
        if sign == 1:
            x, y = (2*x - y) % prime, x
        else:
            x, y = y, (2*y - x) % prime
    return x, y


def check():
    print('panel\tchanged_crossing\t3-colorings\t5-colorings')
    for (title, signs, _), expected in zip(PANELS, [(9, 5), (3, 5), (3, 25)]):
        counts = []
        for prime in (3, 5):
            total = 0
            for left, right in product(range(prime), repeat=2):
                bottom_left, bottom_right = colored_box(left, right, signs, prime)
                east = colored_box(right, bottom_right, FIXED, prime)
                total += east == (left, bottom_left)
            counts.append(total)
        changed = [name for name, a, b in zip('AB', BASE, signs) if a != b]
        if len(changed) != int(signs != BASE) or tuple(counts) != expected:
            raise AssertionError((title, changed, counts))
        print(title, ''.join(changed) or 'none', *counts, sep='\t')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    if parser.parse_args().check:
        check()
    else:
        print(figure())
