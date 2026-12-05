"""Check a complementary low-step reservation on three bit-count rank phases."""

import argparse
import sys
from fractions import Fraction
from math import comb, lcm

from d3_bit_grid_121 import saturates


def phase(n, k, rank, binomials):
    period = 3 * k + 1
    return {(u, v): binomials[u] * binomials[v]
            for u in range(n + 1)
            for v in range((rank - 2 * u) % period, n + 1, period)}


def conflict_edges(left, right, k):
    return [(p, q) for p in left for q in ((p[0], p[1] + 1), (p[0] + 1, p[1] - 1),
                                           (p[0] - k, p[1] - k)) if q in right]


def verify(n, k, middle):
    if not 2 <= k <= n:
        raise ValueError('the three-phase test requires 2 <= k <= n')
    choose = [comb(n, i) for i in range(n + 1)]
    layers = [phase(n, k, middle + offset, choose) for offset in (-1, 0, 1)]
    widths = [sum(layer.values()) for layer in layers]
    first, central, final = widths
    if central >= max(first, final):
        tilt = Fraction(0)
    else:
        tilt = (Fraction(central, first) - Fraction(central, final)) / 2
    denominator = n * (n - 1) * tilt.denominator
    common = denominator * lcm(*widths)
    start, center, end = [{p: w * (common // width) for p, w in layer.items()}
                          for width, layer in zip(widths, layers)]
    demand = center.copy()
    supply = center.copy()
    for (u, v), w in center.items():
        assert w % denominator == 0
        incoming = (w // denominator) * (v * (n - 1) * tilt.denominator
                                         + tilt.numerator * v * (n - v))
        outgoing = w - incoming
        if min(incoming, outgoing) < 0:
            return False, False
        if incoming:
            start[u, v - 1] -= incoming
            demand[u, v] -= incoming
        if outgoing:
            supply[u, v] -= outgoing
            end[u, v + 1] -= outgoing
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 2 * sum(map(len, layers)) + 10))

    def checks(left, right):
        return (min(left.values()) >= 0 and min(right.values()) >= 0
                and sum(left.values()) == sum(right.values())
                and saturates(conflict_edges(left, right, k), left, right))

    return checks(start, demand), checks(supply, end)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, nargs='?')
    parser.add_argument('k', type=int, nargs='?')
    parser.add_argument('--squares', type=int, nargs=2, metavar=('LOW', 'HIGH'))
    parser.add_argument('--middle', type=int)
    parser.add_argument('--radius', type=int, default=0)
    args = parser.parse_args()
    if args.squares is not None:
        low, high = args.squares
        instances = [(k * k, k) for k in range(low, high + 1)]
    elif args.n is not None and args.k is not None:
        instances = [(args.n, args.k)]
    else:
        parser.error('give n and k, or --squares LOW HIGH')
    success = True
    for n, k in instances:
        center = 3 * n // 2 if args.middle is None else args.middle
        for middle in range(center - args.radius, center + args.radius + 1):
            incoming, outgoing = verify(n, k, middle)
            print(n, k, middle, int(incoming), int(outgoing), flush=True)
            success &= incoming and outgoing
    sys.exit(0 if success else 1)
