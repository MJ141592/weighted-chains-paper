"""Verify the terminal deficits at slope 121/50 for 2 <= k <= 2300."""

import argparse
from functools import cache, lru_cache
from itertools import product
from math import comb

from d3_fifth_diagonal import falling
from d3_seventh_eighth import endpoint_types
from d3_twelve_fifths import choose, pair_count


@lru_cache(maxsize=4)
def half_widths(m):
    """Read ranks through the middle from Q P' = m Q' P, P = Q^m."""
    widths = [1]
    for r in range(3 * m // 2):
        numerator = (m - r) * widths[-1]
        if r >= 1:
            numerator += (2 * m - r + 1) * widths[-2]
        if r >= 2:
            numerator += (3 * m - r + 2) * widths[-3]
        widths.append(numerator // (r + 1))
    return widths


def grid_gain(even, other, k):
    left, right = half_widths(even), half_widths(other)
    gap = sum((left[-a - 1] - left[-a - 2]) * (right[-a - 1] - right[-a - 2])
              for a in range((k - 1 - other % 2) // 2 + 1))
    return gap, left[-1] * right[-1]


def sum_costs(free, loss, first, last):
    """Sum binom(free,i) binom(i,loss-i) over a valid interval of costs."""
    if first > last:
        return 0
    term = comb(free, first) * comb(first, loss - first)
    total = term
    for i in range(first, last):
        term = term * (free - i) * (loss - i) // ((2 * i - loss + 1) * (2 * i - loss + 2))
        total += term
    return total


@lru_cache(maxsize=10000)
def interval_count(free, allowance, low, high):
    """Lower bound for all losses between low and high on the same free slots."""
    first = max(0, (high + 1) // 2)
    last = min(allowance, low, free)
    middle = (low + high) // 3
    return (sum_costs(free, high, first, min(middle, last))
            + sum_costs(free, low, max(first, middle + 1), last))


@lru_cache(maxsize=10000)
def block_count(free, allowance, low, high):
    length = (high - low) // 8 + 1
    return min(interval_count(free, allowance, left, min(left + length - 1, high))
               for left in range(low, high + 1, length))


def cap_count(n, even, other, allowance, cap):
    """Count upper-middle pairs for several allocations with all exceptions free."""
    zeros, ones, threes = cap
    size = sum(cap)
    free_slots = even + other
    allocations = [range(max(0, c // 2 - 1), min(c, (c + 1) // 2 + 1) + 1) for c in cap]
    total = 0
    for a, b, c in product(*allocations):
        splits = (choose(zeros, a) * choose(ones, b) * choose(threes, c)
                  * choose(free_slots - size, even - a - b - c))
        if splits:
            left_free = even - a - b
            right_free = other - (zeros - a) - (ones - b)
            left_loss = even // 2 - 2 * a - b + c
            right_loss = other // 2 - 2 * (zeros - a) - (ones - b) + threes - c
            total += splits * pair_count(left_free, left_loss, right_free, right_loss,
                                         allowance, False)
    return total * choose(free_slots, size), choose(free_slots, even) * choose(n, size)


def verify(k, b):
    n, h = 2 * k + b, (b - 1) // 2
    even, other = k - k % 2, k - (k - n) % 2
    free_slots = even + other
    allowance = k - (n - free_slots) // 2 - other % 2
    # Smaller offsets of this parity still exceed floor(2k/5).
    fixed_minimum = 2 * k // 5 + 1
    gap, widths = grid_gain(even, other, k)
    gain = k * gap
    toll = 3 * choose(n, h) ** 2 * widths
    boxes = singletons = 0

    @cache
    def endpoints():
        return set(endpoint_types(b))

    def visit(bounds):
        nonlocal boxes, singletons
        boxes += 1
        (a, A), (o, B), (t, T) = bounds
        size_min, size_max = a + o + t, min(2 * h, A + B + T)
        if size_min > size_max or a + o > h:
            return
        low_digits = min(h, A + B)
        loss_min, loss_max = max(-h, 2 * a + o - T), min(h, 2 * A + B - t)
        if loss_min > loss_max:
            return

        left = (choose(free_slots, size_max) * choose(A, A // 2)
                * choose(B, B // 2) * choose(T, T // 2) * gain)
        right = choose(n, size_max) * 2 ** (A + B + T) * toll
        for fixed in ((t // 16, 0) if t >= 16 else (0,)):
            numerator = left * choose(t, fixed) * falling(fixed_minimum, fixed)
            denominator = right * falling(free_slots - size_min + fixed, fixed)
            budget = allowance - fixed
            for m, limit in ((even, budget // 2), (other, (budget + 1) // 2)):
                eligible = m - (low_digits + 1) // 2 - 1
                low = m // 2 - (loss_max + fixed + 1) // 2 - 2
                high = m // 2 - (loss_min + fixed) // 2 + 2
                numerator *= block_count(eligible, limit, low, high)
            if numerator > denominator:
                return

        width, side = max((hi - lo, side) for side, (lo, hi) in enumerate(bounds))
        if width:
            lo, hi = bounds[side]
            mid = (lo + hi) // 2
            for half in ((lo, mid), (mid + 1, hi)):
                visit(bounds[:side] + (half,) + bounds[side + 1:])
        elif (a, o, t) in endpoints():
            singletons += 1
            numerator, denominator = cap_count(n, even, other, allowance, (a, o, t))
            if numerator * gain <= denominator * toll:
                raise ArithmeticError(f'unpaid endpoint at {(k, b, a, o, t)}')

    visit(((0, h),) * 3)
    return boxes, singletons


def verify_range(first, last):
    comparisons = boxes = singletons = 0
    for k in range(first, last + 1):
        for b in (21 * k // 50 - 1, 21 * k // 50):
            if b > max(10, 2 * k // 5):
                count, caps = verify(k, b)
                comparisons += 1
                boxes += count
                singletons += caps
    return comparisons, boxes, singletons


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first', type=int, nargs='?', default=2)
    parser.add_argument('last', type=int, nargs='?', default=2300)
    args = parser.parse_args()
    if not 2 <= args.first <= args.last <= 2300:
        parser.error('select a nonempty interval in 2..2300')
    counts = verify_range(args.first, args.last)
    print('Checked {} pairs, {} boxes and {} single-cap comparisons.'.format(*counts))
