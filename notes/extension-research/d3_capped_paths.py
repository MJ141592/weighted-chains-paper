"""Exact central size and two-stage path bound in the four-letter cube."""

import argparse
from collections import defaultdict
from decimal import Decimal, localcontext
from math import comb


def central_size(n, k):
    modulus = 3 * k + 1
    counts = [1] + [0] * (modulus - 1)
    for _ in range(n):
        counts = [
            sum(counts[(r - a) % modulus] for a in range(4))
            for r in range(modulus)
        ]
    return counts[(3 * n // 2) % modulus]


def short_terms(n, k):
    """Return multiplicities indexed by path width and number of frozen 0,3 pairs."""
    terms = {(0, 0): 1}
    for _ in range(n):
        following = defaultdict(int)
        for (width, pairs), count in terms.items():
            if width + 1 < k:
                following[width + 1, pairs] += count
            if width:
                following[width, pairs] += count
                following[width - 1, pairs + 1] += count
        terms = following
    return terms


def residue_size(steps, bits, modulus):
    """Central residue in the product of a path and a Boolean cube."""
    center = (steps + bits) // 2
    return sum(
        comb(bits, h)
        for rank in range(center % modulus, steps + bits + 1, modulus)
        for h in range(max(0, rank - steps), min(bits, rank) + 1)
    )


def capped_bound(n, k):
    if n < 0 or k < 1:
        raise ValueError("the dimension must be nonnegative and the separation positive")
    central = central_size(n, k)
    extra = 0
    for (width, pairs), count in short_terms(n, k).items():
        bits = n - width - 2 * pairs
        steps = 3 * width
        local_period = k + 2 * width + 1
        if steps + bits <= 2 * (local_period - 1):
            continue
        local = residue_size(steps, bits, local_period)
        global_phase = residue_size(steps, bits, 3 * k + 1)
        extra += count * (local - global_phase)
    return central, central + extra


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("k", type=int)
    args = parser.parse_args()
    central, upper = capped_bound(args.n, args.k)
    print(f"Central family  {central}")
    print(f"Path bound      {upper}")
    print(f"Difference      {upper - central}")
    with localcontext() as ctx:
        ctx.prec = 14
        print(f"Ratio           {Decimal(upper) / central}")
