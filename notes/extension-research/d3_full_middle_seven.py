"""Verify the small separations in the full-middle-layer theorem through 7k.

Run with Python 3 from any directory. All load comparisons use fractions.
"""

from fractions import Fraction
from itertools import accumulate
from math import comb


LAST_SEPARATION = 79


def rank_sizes(max_dimension, max_rank):
    """Coefficients of (1+x+x^2+x^3)^n for all required n and ranks."""
    rows = [[1]]
    for _ in range(max_dimension):
        previous = rows[-1]
        sums = [0, *accumulate(previous)]
        last = min(max_rank, len(previous) + 2)
        rows.append([
            sums[min(rank + 1, len(previous))] - sums[max(0, rank - 3)]
            for rank in range(last + 1)
        ])
    return rows


def zero_only_bound(n, k, boundary):
    """Bound the three remainder classes when every changed digit was zero."""
    largest = [Fraction(0) for _ in range(3)]
    for gain in range(k + 1, min(boundary, 3 * k) + 1):
        triples, extra = divmod(gain, 3)
        # z/(2z+n-boundary+triples) is monotone on triples <= z <= boundary/3.
        endpoint = triples if n - boundary + triples < 0 else boundary // 3
        ratio = Fraction(endpoint, 2 * endpoint + n - boundary + triples)
        load = ratio**triples
        if extra:
            min_zeros = max(0, n - boundary + 2 * triples)
            max_extra_digits = min(n, boundary // extra)
            load *= Fraction(max_extra_digits, min_zeros + 1)
        largest[extra] = max(largest[extra], load)
    return sum(largest)


def flexible_deep_load(n, k, boundary, digit_counts):
    """Bound the deep load at one target when the last move can use any digit."""
    zeros, ones, _, threes = digit_counts
    largest = {}
    for gain in range(k + 1, min(boundary, 3 * k) + 1):
        triples, extra = divmod(gain, 3)
        if triples > threes:
            continue
        triple_choices = comb(threes, triples)
        if extra == 0:
            load = Fraction(triple_choices, comb(zeros + triples, triples))
            largest[0, 0] = max(largest.get((0, 0), 0), load)
            continue
        for final_digit in range(extra, 4):
            final_choices = digit_counts[final_digit] - (triples if final_digit == 3 else 0)
            if final_choices == 0:
                continue
            source_zeros = zeros + triples + int(final_digit == extra)
            eligible_last = n - threes + int(final_digit == 3) if extra == 1 else zeros + ones + 1
            load = Fraction(triple_choices * final_choices,
                            comb(source_zeros, triples) * eligible_last)
            key = (extra, final_digit)
            largest[key] = max(largest.get(key, 0), load)
    return sum(largest.values())


def boundary_types(n, boundary):
    for threes in range(boundary // 3 + 1):
        low = max(0, n - boundary + 2 * threes)
        high = (2 * n - boundary + threes) // 2
        for zeros in range(low, high + 1):
            twos = boundary - n + zeros - 2 * threes
            ones = 2 * n - boundary - 2 * zeros + threes
            counts = (zeros, ones, twos, threes)
            if min(counts) < 0 or sum(counts) != n or ones + 2 * twos + 3 * threes != boundary:
                raise ValueError(f"invalid type at n={n}, R={boundary}: {counts}")
            yield counts


def verify():
    max_dimension = 7 * LAST_SEPARATION
    max_boundary = (15 * LAST_SEPARATION - 1) // 2
    widths = rank_sizes(max_dimension, max_boundary)
    passed = [0, 0, 0]
    largest_load = Fraction(0)
    largest_case = None
    # The unrestricted results cover k <= 5 in every dimension and k=6 through n=72.
    for k in range(7, LAST_SEPARATION + 1):
        deep_bound = 255 * Fraction(2, 3)**((k + 1) // 3)
        modulus = 3 * k + 1
        for n in range(4 * k + 1, 7 * k + 1):
            # This square already has an unrestricted exact certificate.
            if (n, k) == (49, 7):
                continue
            boundaries = {(3 * n) // 2 - modulus, (3 * n + 1) // 2 - modulus}
            for boundary in sorted(boundaries):
                ordinary = Fraction(widths[n][boundary - 1], widths[n][boundary])
                gap = Fraction(k, 2 * n - boundary - 2 * k + 1)
                if ordinary + gap + deep_bound < 1:
                    passed[0] += 1
                    continue
                if ordinary + gap + zero_only_bound(n, k, boundary) < 1:
                    passed[1] += 1
                    continue
                for counts in boundary_types(n, boundary):
                    load = ordinary + flexible_deep_load(n, k, boundary, counts)
                    zeros, ones, _, _ = counts
                    if zeros <= k:
                        load += Fraction(zeros, ones + 1)
                    if load >= 1:
                        raise ArithmeticError(
                            f"load {load} at n={n}, k={k}, R={boundary}, type={counts}"
                        )
                    if load > largest_load:
                        largest_load = load
                        largest_case = (n, k, boundary, counts)
                passed[2] += 1
    if passed != [6841, 6739, 562]:
        raise ArithmeticError(f"unexpected numbers of comparisons: {passed}")
    print(f"Verified {sum(passed)} boundary ranks ({passed[0]}, {passed[1]}, {passed[2]}).")
    print(f"Largest individual type load: {largest_load} at {largest_case}.")


if __name__ == "__main__":
    verify()
