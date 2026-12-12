"""Verify the gain polynomials for both seven-coordinate constructions."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial, prod


@cache
def weights(n, bounds):
    """Count labelled words by capped sum and number of saturated digits."""
    assert len(bounds) <= n
    assert all(0 <= y - x <= 7 for x, y in zip((0,) + bounds, bounds))
    out = Counter()
    for t in combinations_with_replacement(range(8), n):
        if all(sum(t[:i]) >= v for i, v in enumerate(bounds, 1)):
            out[sum(t), t.count(7)] += factorial(n) // prod(
                factorial(p) for p in Counter(t).values()
            )
    return out


def count(total, n, bounds):
    answer = 0
    for (s, h), multiplicity in weights(n, bounds).items():
        if total >= s:
            lifts = comb(total - s + h - 1, h - 1) if h else int(total == s)
            answer += multiplicity * lifts
    return answer


def gain(a):
    return (
        count(a + 1, 7, (0, 0, 1, 1, 5, 8))
        - count(a - 1, 7, (0, 0, 0, 0, 3, 6))
        - 35 * count(a, 4, (1, 4, 7))
    )


def extra_gain(a):
    return (
        count(a + 3, 7, (0, 0, 2, 4, 8, 15))
        - count(a + 1, 7, (0, 0, 1, 2, 6, 13))
        - 105 * count(a + 1, 4, (2, 6, 13))
    )


def verify(f, start, coefficients):
    # Every term is polynomial of degree at most six for a >= 51.
    assert len(coefficients) <= 7
    for a in range(start, 51 + 7):
        predicted = sum(c * comb(a - start, i) for i, c in enumerate(coefficients))
        assert f(a) == predicted, (f.__name__, a)
    print(f"{f.__name__} verified for every a >= {start}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify(gain, 12, (245, 890, 656, 219, 35, 2))
    verify(extra_gain, 21, (4067, 6776, 2835, 574, 57, 2))
