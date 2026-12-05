"""Replay the sixth diagonal and the finite separation-six interval.

Run with Python 3.9+ and python-flint. The terminal and strip comparisons
need only the standard library. Use --part to select a shorter replay.
"""

import argparse
import gzip
import json
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path

from d3_fifth_diagonal import STRIPS, dominated_profile, falling
from d3_first_diagonal import verify as verify_fibre
from d3_seven_thirds import central_widths, exact_strip, exact_walk_toll


DATA = Path(__file__).with_name('d3-sixth-bases.json.gz')
LAST_SIX = 72


def read_bases():
    with gzip.open(DATA, 'rt') as handle:
        return json.load(handle)


def diagonal(bases):
    for k in range(6, 14):
        n = 2*k + 6
        verify_fibre(k, bases[f'{n},{k}'], n)


def separation_six(bases):
    squares = Path(__file__).with_name('d3-square-bases.json')
    square_basis = json.loads(squares.read_text())['6']
    for n in range(18, LAST_SIX + 1):
        witness = square_basis if n == 36 else bases[f'{n},6']
        verify_fibre(6, witness, n)


def terminal_gain(k, n, exceptional, widths):
    """Expected grid deficit from a specified list of exceptional digits."""
    e = k - k % 2
    v = k - (k-n) % 2
    pairs = (n-e-v) // 2
    sizes = (pairs, pairs, e, v)
    total = 0
    # Each allocation assigns the labelled exceptions to the fixed ones,
    # fixed twos, first free block and second free block, in that order.
    for allocation in product(range(4), repeat=len(exceptional)):
        groups = [[] for _ in sizes]
        for digit, group in zip(exceptional, allocation):
            groups[group].append(digit)
        if any(digit < group + 1 for group in (0, 1) for digit in groups[group]):
            continue
        fixed = (pairs - len(groups[0]) + sum(digit > 1 for digit in groups[0])
                 + sum(digit > 2 for digit in groups[1]))
        if fixed <= 0:
            continue
        rows = dominated_profile(e, tuple(groups[2]))
        cols = dominated_profile(v, tuple(groups[3]))
        missing = sum(a*b*(3*j if v % 2 else 1) for i, a in enumerate(rows) for j, b in enumerate(cols)
                      if fixed + i + j <= k)
        placements = prod(falling(size, len(group)) for size, group in zip(sizes, groups))
        total += placements * missing
    w1, g1 = widths[e]
    w2, g2 = widths[v]
    return Fraction(total*g1*g2, falling(n, len(exceptional))*w1*w2*(8*v if v % 2 else 1))


def grids_and_strips():
    widths = central_widths(17)
    for k in range(14, 18):
        n = 2*k + 6
        budget = exact_walk_toll(k, n)
        if budget != 2*n*(n+1) - 4:
            raise ArithmeticError(f'incorrect walk count at k={k}')
        minimum = min(terminal_gain(k, n, (0,)*a + (1,)*b + (3,)*d, widths)
                      for a in range(3) for b in range(3-a) for d in range(3))
        if minimum <= budget:
            raise ArithmeticError(f'insufficient terminal deficit at k={k}')
        for j, t in STRIPS:
            for p in (0, 2):
                loss, outside = exact_strip(k, 6, j, t, p)
                if loss <= outside:
                    raise ArithmeticError(f'insufficient strip gap at {(k, j, t, p)}')
        print(f'k={k}  terminal deficit >= {int(minimum)} > {budget}  '
              'all ten strip gaps verified', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--part', choices=('all', 'diagonal', 'grids', 'separation-six'),
                        default='all')
    part = parser.parse_args().part
    if part in ('all', 'diagonal', 'separation-six'):
        bases = read_bases()
    if part in ('all', 'diagonal'):
        diagonal(bases)
    if part in ('all', 'grids'):
        grids_and_strips()
    if part in ('all', 'separation-six'):
        separation_six(bases)
