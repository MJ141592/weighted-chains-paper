"""Exact terminal comparisons for k <= n <= 12k/5, using integer arithmetic."""
from functools import lru_cache
from itertools import accumulate, product
from math import comb

from d3_nine_quarters import central_widths
from d3_seven_thirds import exact_walk_toll
from d3_seventh_eighth import endpoint_types


@lru_cache(maxsize=300000)
def choose(n, i):
    return comb(n, i) if 0 <= i <= n else 0


@lru_cache(maxsize=12000)
def block_bound(free, budget, rank_low, rank_high, odd):
    """Uniform lower count for each possible rank loss in the interval."""
    lower_bounds = []
    for parity in (0, 1):
        low = rank_low + (parity - rank_low) % 2
        high = rank_high - (rank_high - parity) % 2
        if high < low:
            continue
        total = 0
        for ones in range(parity, min(low, 2 * budget - high) + 1, 2):
            left = choose(free - ones, (low - ones) // 2)
            right = choose(free - ones, (high - ones) // 2)
            changes = (low + ones) // 2
            total += choose(free, ones) * min(left, right) * (changes if odd else 1)
        lower_bounds.append(total)
    return min(lower_bounds)


@lru_cache(maxsize=8192)
def block_counts(free, loss, budget, odd):
    return tuple(choose(free, i) * choose(i, loss - i) * (i if odd else 1)
                 for i in range(budget + 1))


@lru_cache(maxsize=12000)
def pair_count(f, r, g, s, budget, odd):
    prefix = list(accumulate(block_counts(g, s, budget, odd)))
    return sum(x * y for x, y in zip(block_counts(f, r, budget, False), reversed(prefix)))


def cap_deficit(k, b, cap):
    """Numerator and denominator before multiplying by the middle-gap factors."""
    n = 2 * k + b
    e, v = k - k % 2, k - (k - n) % 2
    ell = (n - e - v) // 2
    zeros, ones, threes = cap
    size = sum(cap)
    total = 0
    ranges = [range(max(0, c // 2 - 1), min(c, (c + 1) // 2 + 1) + 1) for c in cap]
    for a, o, t in product(*ranges):
        ordinary = choose(e + v - size, e - a - o - t)
        ways = choose(zeros, a) * choose(ones, o) * choose(threes, t) * ordinary
        if ways:
            f = e - a - o
            g = v - (zeros - a) - (ones - o)
            r = (e + 1) // 2 - 2 * a - o + t
            s = (v + 1) // 2 - 2 * (zeros - a) - (ones - o) + threes - t
            total += ways * pair_count(f, r, g, s, k - ell, v % 2)
    return total * choose(e + v, size), choose(e + v, e) * choose(n, size)


def check_boxes(k, b, widths):
    n, h = 2 * k + b, (b - 1) // 2
    e, v = k - k % 2, k - (k - n) % 2
    budget = k - (n - e - v) // 2
    first, second = budget // 2, (budget + 1) // 2
    w, gap = widths[e]
    w2, gap2 = widths[v]
    edge_num, edge_den = (3, 8 * v) if v % 2 else (1, 1)
    gain = 2 * gap * gap2 * edge_num
    toll = 5 * choose(n - 1, h - 1) * choose(n - 1, h) * edge_den * w * w2

    @lru_cache(maxsize=1)
    def endpoints():
        return set(endpoint_types(b))

    @lru_cache(maxsize=1)
    def exact_toll():
        return exact_walk_toll(k, n)

    def check(ranges):
        (a, A), (o, B), (t, T) = ranges
        if a + o + t > 2 * h or a + o > h:
            return
        size = min(2 * h, A + B + T)
        low_digits = min(h, A + B)
        d_min, d_max = max(-h, 2 * a + o - T), min(h, 2 * A + B - t)
        if d_min > d_max:
            return
        num = choose(e + v, size) * choose(A, A // 2) * choose(B, B // 2) * choose(T, T // 2) * gain
        den = choose(n, size) * 2 ** (A + B + T) * toll
        for m, available, odd in ((e, first, False), (v, second, v % 2)):
            f = m - (low_digits + 1) // 2 - 1
            r_min = (m + 1) // 2 - (d_max + 1) // 2 - 2
            r_max = (m + 1) // 2 - d_min // 2 + 2
            num *= block_bound(f, available, r_min, r_max, odd)
        if num > den:
            return
        width, i = max((hi - lo, i) for i, (lo, hi) in enumerate(ranges))
        if width:
            lo, hi = ranges[i]
            mid = (lo + hi) // 2
            for half in ((lo, mid), (mid + 1, hi)):
                check(ranges[:i] + (half,) + ranges[i + 1:])
            return
        if (a, o, t) in endpoints():
            num, den = cap_deficit(k, b, (a, o, t))
            if num * gain <= den * toll and num * gain <= 2 * den * w * w2 * edge_den * exact_toll():
                raise ArithmeticError((k, b, a, o, t))

    check(((0, h),) * 3)


def check_profile(k, b):
    n, h = 2 * k + b, (b - 1) // 2
    e, v = k - k % 2, k - (k - n) % 2
    f, ones, twos = 9 * k // 10 - 2, k // 5 - 10, k // 10
    ways = choose(f, ones) * choose(f - ones, twos)
    num = 6 * choose(e + v, 2 * h) * choose(h, h // 2) ** 3 * ways ** 2
    den = (5 * 32 * 16 * k ** 10 * choose(n, 2 * h) * 2 ** (3 * h)
           * choose(n - 1, h - 1) * choose(n - 1, h))
    if num <= den:
        raise ArithmeticError((k, b))


def main():
    widths = central_widths(1700)
    small = large = 0
    for k in range(2, 4000):
        for b in (2 * k // 5 - 1, 2 * k // 5):
            if b <= max(8, k // 3):
                continue
            if k <= 1700:
                check_boxes(k, b, widths)
                small += 1
            else:
                check_profile(k, b)
                large += 1
    print(f'Checked {small} terminal boxes and {large} single-profile comparisons.')


if __name__ == '__main__':
    main()
