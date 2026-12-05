"""Exact finite comparisons for k <= n <= 7k/3 in the four-letter cube.

Run with Python 3.9 or later. The shared counting routines in
d3_nine_quarters.py also use only the standard library.
"""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate
from math import comb

from d3_nine_quarters import (
    binomial_row,
    central_widths,
    ordinary_choices,
    strip_weights,
)


@lru_cache(maxsize=384)
def toll_binomial_sums(m):
    """Prefix sums needed at dimension q=m+1, where h_q <= m/14."""
    coefficient = 1
    totals = [1]
    for i in range(1, m // 14 + 1):
        coefficient = coefficient * (m - i + 1) // i
        totals.append(totals[-1] + coefficient)
    return totals


def two_set_toll(k, n):
    total = 0
    for q in range(n, 2 * k + 2, -2):
        h = (q - 2 * k - 1) // 2
        sums = toll_binomial_sums(q - 1)
        total += 2 * sums[h - 1] * sums[h]
    return total


def exact_walk_toll(k, n):
    """Sum the two endpoint coefficients with their unsplit multiplicities."""
    h = (n - 2 * k - 1) // 2
    counts = {(0, 0): 1}
    total = 0
    for q in range(1, n + 1):
        following = defaultdict(int)
        for (j, t), multiplicity in counts.items():
            if j + t < h:
                following[j + 1, t] += multiplicity
            if j:
                following[j, t] += multiplicity
                following[j - 1, t + 1] += multiplicity
        counts = following
        if q <= 2 * k + 2 or (q - n) % 2:
            continue
        for (j, t), multiplicity in counts.items():
            binary = q - j - 2 * t
            span = binary + 3 * j
            period = k + 2 * j + 1
            for depth in (span // 2 - period, (span + 1) // 2 - period):
                first, last = max(0, depth - 3 * j), min(binary, depth)
                ways = sum(comb(binary, z) for z in range(first, last + 1))
                total += multiplicity * ways
    return total


def terminal_gain(k, n, widths):
    """Numerator and denominator of the two-block expected deficit."""
    u = (n - 2 * k - 1) // 2
    first = u // 2
    second = u - first
    even = k - k % 2
    other = k - (k - n) % 2
    pairs = (n - even - other) // 2
    counts = ordinary_choices(other, second)
    if other % 2:
        counts = [j * count for j, count in enumerate(counts)]
    prefix = list(accumulate(counts))
    ways = 0
    for i, count in enumerate(ordinary_choices(even, first)):
        limit = k - pairs - 2 * u - i
        if limit >= 0:
            ways += count * prefix[min(limit, other)]
    w1, gap1 = widths[even]
    w2, gap2 = widths[other]
    edge_num, edge_den = (3, 8 * other) if other % 2 else (1, 1)
    num = comb(even, first) * comb(other, second) * ways * gap1 * gap2 * edge_num
    den = comb(n, u) * w1 * w2 * edge_den
    return num, den


def check_terminal():
    widths = central_widths(999)
    minimum = None
    cases = 0
    fallbacks = []
    for k in range(18, 1000):
        for b in (k // 3 - 1, k // 3):
            if b < 6:
                continue
            n = 2 * k + b
            num, den = terminal_gain(k, n, widths)
            toll = two_set_toll(k, n)
            if num <= den * toll:
                exact = exact_walk_toll(k, n)
                if exact > toll:
                    raise ArithmeticError(f'walk toll exceeds its bound at {(k, b)}')
                toll = exact
                fallbacks.append((k, b))
            if num <= den * toll:
                raise ArithmeticError(f'terminal deficit fails at {(k, b)}')
            if minimum is None or num * minimum[1] < den * toll * minimum[0]:
                minimum = num, den * toll, k, b
            cases += 1
    num, den, k, b = minimum
    print(f'{cases} terminal comparisons for 18 <= k <= 999')
    print(f'{len(fallbacks)} exact-walk comparisons at (k, b) = {fallbacks}')
    print(f'Minimum terminal ratio at {(k, b)}: {Fraction(num, den)}')


@lru_cache(maxsize=256)
def strip_prefix(span, p):
    return [0, *accumulate(strip_weights(span, p))]


def exact_strip(k, b, j, t, p):
    span = 2 * k + b - j - 2 * t
    d = 3 * j
    length = k - j + 1
    start = (span + 1 - length) // 2
    weights = strip_weights(span, p)
    cutoff = (span - d) // 2
    loss = weights[cutoff] - weights[cutoff - 1]
    # If the cutoff tie is split, a previously unused cutoff column may
    # also replace the cheapest strictly heavier column.
    if (span - d) % 2 and cutoff < span // 2:
        loss = min(loss, weights[cutoff + 1] - weights[cutoff])
    prefix = strip_prefix(span, p)
    outside = prefix[start] + prefix[-1] - prefix[start + length]
    return loss, outside


def check_small_strips():
    cases = 0
    for k in range(18, 102):
        for b in range(6, k // 3 + 1):
            for rises in range(1, (b - 1) // 2 + 1):
                for t in range(rises + 1):
                    j = rises - t
                    for p in (0, 2):
                        loss, outside = exact_strip(k, b, j, t, p)
                        if loss <= outside:
                            raise ArithmeticError(f'strip fails at {(k, b, j, t, p)}')
                        cases += 1
    print(f'{cases} exact strip comparisons for 18 <= k <= 101')


def check_uniform_strips():
    cases = 0
    # Traverse each binomial row once. The inverted bounds on k are
    # equivalent to 2k-1 <= nbin <= floor(7k/3).
    for nbin in range(2 * 102 - 1, 7 * 999 // 3 + 1):
        row = binomial_row(nbin)
        prefix = list(accumulate(row[:nbin // 2 + 1]))
        first = max(102, (3 * nbin + 6) // 7)
        last = min(999, (nbin + 1) // 2)
        for k in range(first, last + 1):
            h = (k // 3 - 1) // 2
            distance = (3 * h + 2) // 2 + 2
            lower = row[nbin // 2 - distance]
            cutoff = (nbin - k + h + 4) // 2
            upper = 6 * (nbin + 1) * prefix[cutoff]
            if lower <= upper:
                raise ArithmeticError(f'uniform strip bound fails at {(k, nbin)}')
            cases += 1
    print(f'{cases} uniform strip comparisons for 102 <= k <= 999')


if __name__ == '__main__':
    check_terminal()
    check_small_strips()
    check_uniform_strips()
