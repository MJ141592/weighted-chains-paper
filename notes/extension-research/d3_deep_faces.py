"""Exact checks for the third and fourth diagonals. Requires python-flint for the fibre bases."""
from fractions import Fraction
from math import comb
from pathlib import Path
import json

from d3_first_diagonal import rank_sizes, verify


def profile(m):
    def binomial(i):
        return comb(m - 2, i) if 0 <= i <= m - 2 else 0
    return [sum(binomial(y - a) for a in range(3)) for y in range(m + 1)]


def strip_optimum(k, m, d):
    weights = profile(m)
    states = {(k + 1,) * (d + 1): 0}
    for y, weight in enumerate(weights):
        following = {}
        for ages, score in states.items():
            aged = tuple(min(k + 1, i + 1) for i in ages)
            following[aged] = max(following.get(aged, 0), score)
            for a in range(d + 1):
                if y == 0 and (d == 0 or a != d):
                    continue
                if y == m and (d == 0 or a != 0):
                    continue
                if ages[a] <= k or any(i < k for i in ages[:a]):
                    continue
                target = aged[:a] + (1,) + aged[a + 1:]
                following[target] = max(following.get(target, 0), score + weight)
        states = following
    return max(states.values())


def strip_checks():
    for k in range(10, 200):
        for offset in (3, 4):
            for d in (0, 3):
                m = 2 * k + offset - (2 if d == 0 else 1)
                w = profile(m)
                best = sorted(w, reverse=True)[:d + 1]
                if k < 15:
                    if strip_optimum(k, m, d) != sum(best):
                        raise ValueError(f"incorrect strip maximum at k={k}, m={m}, d={d}")
                else:
                    levels = sorted(set(w), reverse=True)
                    gap = min(a - b for a, b in zip(levels, levels[1:]) if a >= best[-1])
                    start = (m + 1 - k) // 2
                    if sum(w[:start]) + sum(w[start + k:]) >= gap:
                        raise ValueError(f"insufficient gap at k={k}, m={m}, d={d}")


def face_checks():
    p = rank_sizes(10)
    even = 360 * Fraction(p[15] - p[14], p[15])
    if even * Fraction(7, 24) <= 3:
        raise ValueError("insufficient deficit on the ten-dimensional face")
    odd_width = rank_sizes(11)
    odd = Fraction(odd_width[16] - odd_width[15], odd_width[16]) * sum(
        h * (1 - Fraction(p[17], p[16 - j])) for j, h in enumerate([405, 360])
    )
    if odd * Fraction(7, 25) <= 1:
        raise ValueError("insufficient deficit on the eleven-dimensional face")
    print('Conditional even and odd deficits', even, odd)


if __name__ == '__main__':
    strip_checks()
    face_checks()
    bases = json.loads(Path(__file__).with_name('d3-deep-face-bases.json').read_text())
    for offset, limit in [(3, 10), (4, 9)]:
        for k in range(2, limit + 1):
            n = 2 * k + offset
            verify(k, bases[f'{n},{k}'], n)
