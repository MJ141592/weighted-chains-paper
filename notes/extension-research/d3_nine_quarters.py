"""Exact finite comparisons for k <= n <= 9k/4 in the four-letter cube.

No third-party packages are needed. The formulas and the analytic large-k
bounds are in d3-nine-quarters.tex. Run with Python 3.9 or later.
"""

from fractions import Fraction
from functools import lru_cache
from math import comb


def central_widths(limit):
    """Store the middle width and its gap above the preceding rank."""
    result = []
    row = [1]
    for m in range(1, limit + 1):
        padded = [0, 0, 0] + row + [0, 0, 0]
        row = [sum(padded[i:i + 4]) for i in range(3 * m + 1)]
        c = 3 * m // 2
        result.append((row[c], row[c] - row[c - 1]))
    return [(1, 1)] + result


@lru_cache(maxsize=64)
def binomial_row(n):
    row = [1]
    for i in range(1, n + 1):
        row.append(row[-1] * (n - i + 1) // i)
    return row


def ordinary_choices(m, h):
    """Counts by Hamming cost when h marked digits are zero and others <= 2."""
    free = m - h
    loss = (m + 1) // 2 - 2 * h
    counts = [0] * (m + 1)
    for q in range(max(0, (loss + 1) // 2), min(free, loss) + 1):
        counts[q] = comb(free, q) * comb(q, loss - q)
    return counts


def terminal_comparison(k, b, widths):
    n = 2 * k + b
    h = (b - 1) // 2
    even = k - k % 2
    other = k - (k - n) % 2
    pairs = (n - even - other) // 2
    # Sum over allowable Hamming distances. In an odd block each changed
    # ordinary position supplies a distinct middle edge.
    counts = ordinary_choices(other, 0)
    prefix = []
    total = 0
    for j, count in enumerate(counts):
        total += count * (j if other % 2 else 1)
        prefix.append(total)
    word_pairs = 0
    for i, count in enumerate(ordinary_choices(even, h)):
        limit = k - pairs - 2 * h - i
        if limit >= 0:
            word_pairs += count * prefix[min(limit, other)]
    w1, gap1 = widths[even]
    w2, gap2 = widths[other]
    edges_numer, edges_denom = (3, 8 * other) if other % 2 else (1, 1)
    gain_numer = comb(even, h) * word_pairs * gap1 * gap2 * edges_numer
    gain_denom = comb(n, h) * w1 * w2 * edges_denom
    first = sum(comb(n, i) << i for i in range(h + 1))
    second = sum(comb(n, i) for i in range(h + 1))
    toll = 2 * (h + 1) * first * second
    return gain_numer, gain_denom * toll


def check_terminal():
    widths = central_widths(999)
    minimum = None
    cases = 0
    for k in range(24, 1000):
        # In each parity use the largest allowed b, padding the marked set
        # to its size there. This comparison covers all smaller b of that
        # parity, with identical free blocks and fewer fixed pairs.
        for b in (k // 4, k // 4 - 1):
            if b < 6:
                continue
            a, z = terminal_comparison(k, b, widths)
            if a <= z:
                raise ArithmeticError(f'terminal deficit fails at {(k, b)}')
            if minimum is None or a * minimum[1] < z * minimum[0]:
                minimum = a, z, k, b
            cases += 1
    a, z, k, b = minimum
    print(f'{cases} terminal comparisons; minimum at k={k}, b={b}: {Fraction(a, z)}')


@lru_cache(maxsize=256)
def strip_weights(span, p):
    row = binomial_row(span - p)
    return [sum(row[max(0, y - p):y + 1]) for y in range(span + 1)]


def exact_strip(k, b, j, t, p):
    s = 2 * k + b - j - 2 * t
    d = 3 * j
    length = k - j + 1
    start = (s + 1 - length) // 2
    w = strip_weights(s, p)
    # Left-half positive gaps through and including the first weight
    # strictly below the (d+1)st largest weight.
    gap = min(w[y] - w[y - 1] for y in range((s - d) // 2, s // 2 + 1))
    tail = sum(w[:start]) + sum(w[start + length:])
    return gap, tail


def check_strips():
    cases = 0
    for k in range(24, 64):
        for b in range(6, k // 4 + 1):
            for a in range(1, (b - 1) // 2 + 1):
                for t in range(a + 1):
                    for p in (0, 2):
                        j = a - t
                        gap, tail = exact_strip(k, b, j, t, p)
                        if gap <= tail:
                            raise ArithmeticError(f'strip fails at {(k, b, j, t, p)}')
                        cases += 1
    print(f'{cases} exact small strip comparisons')
    cases = 0
    for k in range(64, 400):
        b = k // 4
        h = (b - 1) // 2
        d = (3 * h + 2) // 2 + 2
        for nbin in range(2 * k - 1, 2 * k + b + 1):
            row = binomial_row(nbin)
            gap = row[nbin // 2 - d]
            last = (nbin - k + h + 4) // 2
            tail = 6 * (nbin + 1) * sum(row[:last + 1])
            if gap <= tail:
                raise ArithmeticError(f'uniform strip bound fails at {(k, nbin)}')
            cases += 1
    print(f'{cases} uniform binomial strip comparisons')


if __name__ == '__main__':
    check_terminal()
    check_strips()
