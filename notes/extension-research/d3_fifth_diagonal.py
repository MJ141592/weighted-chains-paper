"""Replay the exact certificates in d3-fifth-diagonal.tex.

Run with Python 3.9+ and python-flint. Only the fibre checks need flint.
Use --part to run one of the independent finite checks.
"""
import argparse
import gzip
import json
from fractions import Fraction
from functools import cache, lru_cache
from itertools import product
from math import comb, prod
from pathlib import Path

from d3_first_diagonal import verify as verify_fibre


STRIPS = ((0, 1), (1, 0), (0, 2), (1, 1), (2, 0))


@cache
def widths(dimension):
    """Coefficients of (1 + z + z^2 + z^3)^dimension."""
    if dimension == 0:
        return (1,)
    previous = widths(dimension - 1)
    return tuple(sum(previous[max(0, i-3):i+1]) for i in range(3*dimension + 1))


def fibre_checks(extra=False):
    data = Path(__file__).with_name('d3-fifth-bases.json.gz')
    with gzip.open(data, 'rt') as handle:
        bases = json.load(handle)
    if extra:
        # The previously certified square (25,5) uses its original basis.
        squares = json.loads(Path(__file__).with_name('d3-square-bases.json').read_text())
        for n in range(15, 38):
            basis = squares['5'] if n == 25 else bases[f'{n},5']
            verify_fibre(5, basis, n)
    else:
        for k in range(5, 14):
            n = 2*k + 5
            verify_fibre(k, bases[f'{n},{k}'], n)


def falling(n, length):
    return prod(range(n-length+1, n+1))


@cache
def dominated_profile(dimension, exceptional):
    """Count dominated lower-middle words by number of strict coordinates.

    The cap contains the specified exceptional digits and otherwise twos.
    Among h changed twos, a loss of q uses exactly q-h decreases by two.
    """
    twos = dimension - len(exceptional)
    loss = sum(exceptional) + 2*twos - 3*dimension//2
    counts = [0] * (dimension + 1)
    for drops in product(*(range(a+1) for a in exceptional)):
        changed = sum(drop > 0 for drop in drops)
        needed = loss - sum(drops)
        for h in range(max(0, (needed+1)//2), min(twos, needed)+1):
            counts[h+changed] += comb(twos, h) * comb(h, needed-h)
    return counts


def grid_deficit(k, exceptional):
    """Expected loss from the six fixed digits and the two random chains."""
    n = 2*k + 5
    even = 2*(k//2)
    odd = 2*k - 1 - even
    sizes = (3, 3, even, odd)
    total = 0
    for bins in product(range(4), repeat=len(exceptional)):
        assigned = tuple(zip(exceptional, bins))
        if any(group < 2 and digit < group+1 for digit, group in assigned):
            continue
        per_bin = [bins.count(group) for group in range(4)]
        placements = prod(falling(size, h) for size, h in zip(sizes, per_bin))
        if placements == 0:
            continue
        fixed_cost = 3 - per_bin[0] + sum(group < 2 and digit != group+1
                                          for digit, group in assigned)
        rows = dominated_profile(even, tuple(a for a, group in assigned if group == 2))
        cols = dominated_profile(odd, tuple(a for a, group in assigned if group == 3))
        edges = sum(a*b*j for i, a in enumerate(rows) for j, b in enumerate(cols)
                    if fixed_cost+i+j <= k)
        total += placements * edges
    r, s = 3*even//2, 3*odd//2
    u, v = widths(even), widths(odd)
    gap = (u[r]-u[r-1]) * (v[s]-v[s-1])
    return Fraction(3*gap*total, 8*odd*u[r]*v[s]*falling(n, len(exceptional)))


def grid_checks():
    for k in range(14, 29):
        n = 2*k+5
        minimum = min(grid_deficit(k, (0,)*a + (1,)*b + (3,)*d)
                      for a in range(3) for b in range(3-a) for d in range(3))
        if minimum <= n*(n+1):
            raise ValueError(f'insufficient two-block deficit at k={k}: {minimum}')
        print(f'k={k:2d}  floor of minimum grid deficit={int(minimum)}', flush=True)


def antichain_deficit(k):
    """Lower bound after requiring two marked coordinates to stay free."""
    n = 2*k + 5
    m = k if k % 2 else k-1
    c = 3*m//2
    w = widths(m)
    edges = 0
    for a in range((m-7)//4+1):
        b = (m-7)//2 - 2*a
        if a+b <= (m-13)//2:
            edges += comb(m-2, a)*comb(m-2-a, b)*(a+b)
    survival = Fraction(m*(m-1), n*(n-1))
    return survival * Fraction(3*edges*(w[c]-w[c-1]), 8*m*w[c])


def antichain_checks():
    for k in range(29, 402):
        n = 2*k + 5
        if antichain_deficit(k) <= n*(n+1):
            raise ValueError(f'insufficient antichain deficit at k={k}')
    print('Single-antichain deficits verified for 29 <= k <= 401.', flush=True)


@lru_cache(maxsize=16)
def binomial_row(n):
    row = [1]
    for j in range(1, n+1):
        row.append(row[-1]*(n-j+1)//j)
    return row


def strip_weights(span, p):
    row = binomial_row(span-p)
    return [sum(row[max(0, y-p):y+1]) for y in range(span+1)]


def check_strip(k, j, t, p):
    """Bound the score of every permitted trace on one finite strip."""
    span = 2*k+5-j-2*t
    width = k-j+1
    start = (span+1-width)//2
    stop = start + width
    weights = strip_weights(span, p)
    rows = 3*j+1
    target = sum(sorted(weights, reverse=True)[:rows])
    words = [tuple(max(0, min(3, a-3*i)) for i in range(j)) for a in range(rows)]
    allowed = [sum(1 << a for a, word in enumerate(words)
                   if y+t+sum(v >= 2 for v in word) > 2
                   and span-y+t+sum(v <= 1 for v in word) > 2)
               for y in range(span+1)]
    distances = [[sum(u != v for u, v in zip(a, b)) for b in words] for a in words]
    compatible = {(a, dy): sum(1 << b for b in range(rows)
                                if (dy < 0 and b > a) or (dy > 0 and b < a)
                                or abs(dy)+distances[a][b] > k)
                  for a in range(rows) for dy in range(-k, k+1)}

    def block_bound(masks, left, right):
        # Within this window rows strictly descend; each column is optional.
        # best[b] uses rows b,...,rows-1 in the columns processed so far.
        best = [0] * (rows+1)
        for y in range(left, right):
            old = best.copy()
            for b in reversed(range(rows)):
                pick = old[b+1]+weights[y] if masks[y] & (1 << b) else 0
                best[b] = max(old[b], best[b+1], pick)
        return best[0]

    def outer_bound(masks, left, right):
        return sum(block_bound(masks, i, min(right, i+width))
                   for i in range(left, right, width))

    def visit(masks, left, right, score):
        bound = (score + outer_bound(masks, left, start) + block_bound(masks, start, stop)
                 + outer_bound(masks, stop, right))
        if bound <= target:
            return
        if left == start and right == stop:
            raise ValueError(f'unpaid strip at {(k, j, t, p)}: {bound} > {target}')
        if left < start and (right == stop or weights[left] >= weights[right-1]):
            y = left
            left += 1
        else:
            y = right-1
            right -= 1
        visit(masks, left, right, score)
        for a in range(rows):
            if masks[y] & (1 << a):
                selected = masks.copy()
                for z in range(max(0, y-k), min(span, y+k)+1):
                    selected[z] &= compatible[a, z-y]
                visit(selected, left, right, score+weights[y])

    visit(allowed, 0, span+1, 0)


def strip_checks():
    for k in range(14, 29):
        for j, t in STRIPS:
            for p in (0, 2):
                check_strip(k, j, t, p)
    print('All 150 finite strips verified for 14 <= k <= 28.', flush=True)
    for k in range(29, 402):
        for j, t in STRIPS:
            span = 2*k+5-j-2*t
            width = k-j+1
            start = (span+1-width)//2
            for p in (0, 2):
                w = strip_weights(span, p)
                last = sorted(w, reverse=True)[3*j]
                levels = sorted(set(w), reverse=True)
                gap = min(a-b for a, b in zip(levels, levels[1:]) if a >= last)
                if sum(w[:start]) + sum(w[start+width:]) >= gap:
                    raise ValueError(f'insufficient strip gap at {(k, j, t, p)}')
    print('All 3730 strip gaps verified for 29 <= k <= 401.', flush=True)


if __name__ == '__main__':
    checks = {'fibres': fibre_checks, 'grids': grid_checks, 'antichains': antichain_checks,
              'strips': strip_checks, 'separation-five': lambda: fibre_checks(extra=True)}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--part', choices=['all', *checks], default='all')
    args = parser.parse_args()
    for check in checks.values() if args.part == 'all' else [checks[args.part]]:
        check()
