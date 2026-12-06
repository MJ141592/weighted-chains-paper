"""Exact terminal comparisons for 2301 <= k < 8000 and strip checks below k=1001."""
from itertools import accumulate
from math import comb, isqrt

from d3_nine_quarters import binomial_row
from d3_seven_thirds import exact_strip


def terminal_interval(lower, upper, many_exceptions):
    """Uniform lower deficit and upper toll throughout an integer interval."""
    offset = 21 * upper // 50
    h = (offset - 1) // 2
    fixed_pairs = (offset + 2) // 2
    ambient = 2 * upper + offset
    free_total = 2 * lower - 2
    eligible = lower - 2 - (h + 1) // 2
    fixed_threes = lower // 100 if many_exceptions else 0
    small_cutoff = 144 * upper // 400
    size = 2 * h if many_exceptions else min(2 * h, small_cutoff)

    allocation_num = allocation_den = 1
    if many_exceptions:
        minimum_size = 144 * lower // 400
        minimum_threes = minimum_size - h
        allocation_num = comb(minimum_threes, fixed_threes) * comb(2 * lower // 5, fixed_threes)
        allocation_den = comb(2 * upper - minimum_size + fixed_threes, fixed_threes)

    loss_low = (lower - 1) // 2 - (h + fixed_threes + 1) // 2 - 2
    loss_high = upper // 2 + (h - fixed_threes + 1) // 2 + 2
    budget = (lower - fixed_pairs - fixed_threes - 1) // 2
    block_counts = []
    for quarter in range(4):
        left = loss_low + (loss_high - loss_low) * quarter // 4
        right = loss_low + (loss_high - loss_low) * (quarter + 1) // 4
        for parity in (0, 1):
            low = left + (parity - left) % 2
            high = right - (right - parity) % 2
            if high < low:
                continue
            ones = min(low, 2 * budget - high, 22 * lower // 100)
            ones -= (ones - parity) % 2
            if ones < 0 or ones > eligible:
                return False
            two_low, two_high = (low - ones) // 2, (high - ones) // 2
            if two_low < 0 or two_high > eligible - ones:
                return False
            block_counts.append(comb(eligible, ones) * min(
                comb(eligible - ones, two_low), comb(eligible - ones, two_high)))

    numerator = (2 * min(block_counts)**2 * comb(free_total, size) * allocation_num
                 * comb(h, h // 2)**3)
    denominator = (5 * comb(ambient - 1, h - 1) * comb(ambient - 1, h)
                   * comb(ambient, size) * allocation_den * 2**(3 * h)
                   * 2000 * (isqrt(upper) + 1))
    return numerator > denominator


def check_terminal():
    lower = 2301
    tested = 0
    while lower < 8000:
        upper = min(7999, lower + lower // 500)
        while not all(terminal_interval(lower, upper, many) for many in (False, True)):
            if upper == lower:
                raise ArithmeticError(f'terminal comparison failed at k={lower}')
            upper = (upper + lower) // 2
        lower = upper + 1
        tested += 1
    print(f'Both endpoint comparisons hold on {tested} intervals covering 2301 <= k < 8000.')


def check_strips():
    direct = 0
    for k in range(2, 251):
        for b in range(max(2 * k // 5 + 1, 11), 21 * k // 50 + 1):
            for rises in range(1, (b - 1) // 2 + 1):
                for t in range(rises + 1):
                    for seed in (0, 2):
                        gap, outside = exact_strip(k, b, rises - t, t, seed)
                        if gap <= outside:
                            raise ArithmeticError((k, b, rises, t, seed))
                        direct += 1
    uniform = 0
    for m in range(501, 121 * 1000 // 50 + 1):
        row = binomial_row(m)
        sums = list(accumulate(row[:m // 2 + 1]))
        for k in range(max(251, (50 * m + 120) // 121), min(1000, (m + 1) // 2) + 1):
            h = (21 * k // 50 - 1) // 2
            index = m // 2 - (3 * h + 2) // 2 - 2
            cutoff = (m - k + h + 4) // 2
            if row[index] <= 6 * (m + 1) * sums[cutoff]:
                raise ArithmeticError((k, m))
            uniform += 1
    print(f'{direct} individual and {uniform} uniform strip comparisons hold.')


if __name__ == '__main__':
    check_terminal()
    check_strips()
