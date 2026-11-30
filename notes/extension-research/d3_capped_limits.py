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


def square_lower_sum(upper_exponentials):
    """Lower bound on the excess of the finite path bound at square scale."""
    grid = 2048
    normal_grid = 4096
    exp_steps = 8192
    lower = [SCALE]
    for _ in range(16 * exp_steps):
        lower.append(lower[-1] * (exp_steps - 1) // exp_steps)

    def exp_upper(x):
        return Fraction(upper_exponentials[int(x * EXP_GRID)], SCALE)

    pi_upper = Fraction(355, 113)
    assert lower[ceil(exp_steps * pi_upper**2 / 4)] * 10000 >= 847 * SCALE
    decay = Fraction(2467, 1000)
    mode_ratio = Fraction(3, 2) * exp_upper(5 * decay)
    assert 2 * exp_upper(4 * decay) / (1 - mode_ratio) < Fraction(1, 9000)
    assert exp_upper(Fraction(225, 16)) < Fraction(1, 10**6)
    theta_decay = Fraction(274, 100)
    central = (1 + 2 * exp_upper(theta_decay) / (1 - exp_upper(3 * theta_decay))) / 3
    assert central < Fraction(377, 1000)

    # Right endpoints give lower masses on the positive, decreasing Gaussian tail.
    prefix = [0]
    for j in range(1, 2 * normal_grid + 1):
        index = ceil(Fraction(4 * exp_steps * j * j, normal_grid**2))
        prefix.append(prefix[-1] + lower[index])
    total = 0
    for j in range(3 * grid // 4):
        left, right = Fraction(j, grid), Fraction(j + 1, grid)
        z = Fraction(31415, 10000) * min(left, 1 - right)
        sine = z - z**3 / 6 + z**5 / 120 - z**7 / 5040
        density = Fraction(209, 100) * max(0, Fraction(847, 10000) * sine - Fraction(1, 9000))
        first = ceil(normal_grid * (1 + right / 2))
        last = min(2 * normal_grid, int(normal_grid * (1 + 7 * left / 2)))
        rectangle = max(0, prefix[last] - prefix[first])
        mass = Fraction(9 * rectangle, 4 * normal_grid * SCALE)
        excess = max(0, mass - Fraction(1, 10**6))
        total += int(SCALE * density * excess)
    return Fraction(total * 1000, grid * SCALE * 377)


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
    lower = square_lower_sum(exponentials)
    assert lower > Fraction(1, 5000)
    print(f"Lower bound on square excess  {lower}")


if __name__ == "__main__":
    main()
