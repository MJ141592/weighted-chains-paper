"""Exact small-parameter strip comparisons for n <= 12k/5."""
from itertools import accumulate

from d3_nine_quarters import binomial_row
from d3_seven_thirds import exact_strip


def check_individual(k):
    count = 0
    for b in range(max(9, k // 3 + 1), 2 * k // 5 + 1):
        for rises in range(1, (b - 1) // 2 + 1):
            for t in range(rises + 1):
                for seed in (0, 2):
                    loss, outside = exact_strip(k, b, rises - t, t, seed)
                    if loss <= outside:
                        raise ArithmeticError((k, b, rises - t, t, seed))
                    count += 1
    return count


def check():
    direct = sum(check_individual(k) for k in range(2, 184))
    pairs = 0
    for m in range(2 * 184 - 1, 12 * 599 // 5 + 1):
        row = binomial_row(m)
        sums = list(accumulate(row[:m // 2 + 1]))
        for k in range(max(184, (5 * m + 11) // 12), min(599, (m + 1) // 2) + 1):
            h = (2 * k // 5 - 1) // 2
            distance = (3 * h + 2) // 2 + 2
            cutoff = (m - k + h + 4) // 2
            if row[m // 2 - distance] <= 6 * (m + 1) * sums[cutoff]:
                raise ArithmeticError((k, m))
            pairs += 1
    print(f'{direct} individual strip gaps and {pairs} uniform comparisons hold.')


if __name__ == '__main__':
    check()
