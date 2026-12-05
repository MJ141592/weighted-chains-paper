"""Check exact labelled triangle couplings on three consecutive rank residues."""

import argparse
from math import comb
import sys

from d3_bit_grid_121 import saturates


def phase_types(n, k, rank):
    """Enumerate exactly the four digit counts of the prescribed rank residue."""
    layer = {}
    period = 3 * k + 1
    for threes in range(n + 1):
        ways_three = comb(n, threes)
        for twos in range(n - threes + 1):
            remaining = n - threes - twos
            ways_high = ways_three * comb(n - threes, twos)
            first_one = (rank - 3 * threes - 2 * twos) % period
            for ones in range(first_one, remaining + 1, period):
                counts = (remaining - ones, ones, twos, threes)
                layer[counts] = ways_high * comb(remaining, ones)
    return layer


def successors(counts, k):
    """Yield the ordinary increases and the possible reset to the next phase."""
    for digit in range(3):
        if counts[digit]:
            next_counts = list(counts)
            next_counts[digit] -= 1
            next_counts[digit + 1] += 1
            yield tuple(next_counts), False
    zeros, ones, twos, threes = counts
    if threes >= k:
        yield (zeros + k, ones, twos, threes - k), True


def incoming(source, middle, n, k):
    """Reserve incoming 2→3 steps precisely where an outgoing reset is possible."""
    first_width = sum(source.values())
    middle_width = sum(middle.values())
    supply = {}
    for counts, ways in source.items():
        twos_to_reserve = counts[2] if counts[3] + 1 >= k else 0
        supply[counts] = ways * (n * middle_width - first_width * twos_to_reserve)
    if min(supply.values()) < 0:
        return False

    # Each middle demand has an ordinary-only part and a part open to resets.
    demand = {}
    for counts, ways in middle.items():
        zeros, _, _, threes = counts
        reserved = threes if threes >= k else 0
        unit = first_width * ways
        demand[counts, False] = unit * (n - reserved - zeros)
        demand[counts, True] = unit * zeros

    edges = []
    for counts in source:
        for target, reset in successors(counts, k):
            if not reset and demand[target, False]:
                edges.append((counts, (target, False)))
            if demand[target, True]:
                edges.append((counts, (target, True)))
    return saturates(edges, supply, demand)


def positive_pair(left, right, k):
    """Check that every type edge can be assigned strictly positive mass."""
    left_width = sum(left.values())
    right_width = sum(right.values())
    supply = {t: 8 * right_width * w for t, w in left.items()}
    demand = {t: 8 * left_width * w for t, w in right.items()}
    edges = []
    for t in left:
        for u, _ in successors(t, k):
            edges.append((t, u))
            supply[t] -= 1
            demand[u] -= 1
    return min(supply.values()) >= 0 and min(demand.values()) >= 0 and saturates(edges, supply, demand)


def verify(n, k):
    if not 2 <= k <= n:
        raise ValueError('expected 2 <= k <= n')
    center = 3 * n // 2
    left, middle, right = [phase_types(n, k, center + step) for step in (-1, 0, 1)]
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 3 * sum(map(len, (left, middle, right))) + 10))
    if not incoming(left, middle, n, k):
        raise ValueError(f'incoming reservation failed at {(n, k)}')
    # For even n the two problems agree under digit reflection.
    if n % 2:
        reflected_right = {t[::-1]: w for t, w in right.items()}
        reflected_middle = {t[::-1]: w for t, w in middle.items()}
        if not incoming(reflected_right, reflected_middle, n, k):
            raise ValueError(f'outgoing reservation failed at {(n, k)}')
    widths = [sum(layer.values()) for layer in (left, middle, right)]
    if not (widths[0] < widths[1] and (widths[1] == widths[2] if n % 2 else widths[2] < widths[1])):
        raise ValueError(f'unexpected central rank widths at {(n, k)}')
    if n % 2 and not positive_pair(middle, right, k):
        raise ValueError(f'positive matching failed for the tied pair at {(n, k)}')
    print(f'n={n} k={k} verified {sum(map(len, (left, middle, right)))} types, maximum {widths[1]}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', nargs='?', type=int)
    parser.add_argument('k', nargs='?', type=int)
    parser.add_argument('--squares', type=int, nargs=2, metavar=('LOW', 'HIGH'))
    args = parser.parse_args()
    if args.squares:
        first, last = args.squares
        if not 2 <= first <= last:
            parser.error('expected 2 <= LOW <= HIGH')
        for k in range(first, last + 1):
            verify(k * k, k)
    elif args.n is not None and args.k is not None:
        verify(args.n, args.k)
    else:
        parser.error('give n and k, or --squares LOW HIGH')
