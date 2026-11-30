"""Rational upper sums for the critical-scale integral in d3-capped-paths.tex."""

from fractions import Fraction
from math import ceil


GRID = 256
SCALE = 10**15
EXP_GRID = 1024
TAIL = Fraction(1, 10**7)


def exp_table():
    """Upper bounds on exp(-i/1024), in units of 10^-15."""
    values = [SCALE]
    for _ in range(40 * EXP_GRID):
        values.append((values[-1] * EXP_GRID + EXP_GRID) // (EXP_GRID + 1))
    return values


def integral_bound(low, high, exponentials):
    def exp_upper(x):
        index = min(int(x * EXP_GRID), len(exponentials) - 1)
        return Fraction(exponentials[index], SCALE)

    modes = [
        (h, exp_upper(Fraction(2467, 1000) * h * h / (high * high)))
        for h in (1, 2)
    ]
    upper_sum = 0
    for j in range(GRID):
        u, v = Fraction(j, GRID), Fraction(j + 1, GRID)
        density = TAIL
        for h, decay in modes:
            sine = min(1, Fraction(22, 7) * h * v, Fraction(22, 7) * h * (1 - u))
            density += h * decay * sine
        translates = TAIL
        for a in (1, 2, 3):
            b = low * (a + (2 * a - Fraction(3, 2)) * u)
            translates += exp_upper(4 * b * b) * min(6 * high * v, 1 / (4 * b))
        upper_sum += ceil(SCALE * Fraction(53, 8) / low * density * translates)
    return upper_sum


def main():
    exponentials = exp_table()
    assert 6 * exponentials[22 * EXP_GRID] * 10**7 < SCALE
    assert exponentials[16 * EXP_GRID] * 10**7 < 4 * SCALE
    largest = max(
        integral_bound(Fraction(i, GRID), Fraction(i + 1, GRID), exponentials)
        for i in range(GRID // 2, GRID)
    )
    square = integral_bound(Fraction(1), Fraction(1), exponentials)
    denominator = GRID * SCALE
    assert Fraction(largest, denominator) < Fraction(8, 10000)
    assert Fraction(square, denominator) < Fraction(27, 100000)
    print(f"Maximum upper sum on [1/2,1]  {largest}/{denominator}")
    print(f"Upper sum at lambda=1         {square}/{denominator}")


if __name__ == "__main__":
    main()
