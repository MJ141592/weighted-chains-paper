"""Verify the unrestricted (n,k)=(100,10) square by integer arithmetic.

The only input is the positive integer numerator at each exterior digit type
up to reflection, in the order used by d3_first_diagonal.types.
"""
import gzip
import json
from math import comb, lcm
from pathlib import Path

from d3_first_diagonal import rank, rank_sizes, types


def verify(path):
    n, k = 100, 10
    modulus = 3 * k + 1
    central = (3 * n // 2) % modulus
    with gzip.open(path, 'rt', encoding='utf-8') as stream:
        data = json.load(stream)
    denominator = data['denominator']
    numerators = data['numerators']
    if type(denominator) is not int or denominator <= 0:
        raise ValueError('the common denominator must be a positive integer')
    if any(type(x) is not int or x <= 0 for x in numerators):
        raise ValueError('the exterior multipliers must be positive integers')
    outside = list(types(n - k))
    factors = dict(zip((z for z in outside if z <= z[::-1]), numerators, strict=True))
    widths = rank_sizes(k)
    common = lcm(*widths)
    scale = denominator * comb(n, k) * common
    weights = {
        z: factors[min(z, z[::-1])] * widths[(central - rank(z)) % modulus]
        for z in outside
    }
    active = [(u, common // widths[rank(u)]) for u in types(k)]
    choose = [[comb(t, j) for j in range(k + 1)] for t in range(n + 1)]
    checked = 0
    for t in types(n):
        if t > t[::-1]:
            continue
        a, b, c, d = t
        price = 0
        for (i, j, l, m), reciprocal in active:
            if i <= a and j <= b and l <= c and m <= d:
                ways = choose[a][i] * choose[b][j] * choose[c][l] * choose[d][m]
                price += ways * reciprocal * weights[a-i, b-j, c-l, d-m]
        if rank(t) % modulus == central:
            if price > scale:
                raise ValueError(f'overpriced central type {t}')
        elif price <= scale:
            raise ValueError(f'underpriced outside type {t}')
        checked += 1 if t == t[::-1] else 2
    if checked != comb(n + 3, 3):
        raise ValueError('the reflection representatives do not cover all word types')
    ranks = rank_sizes(n)
    print(f'Verified {checked} word types and {len(numerators)} multipliers. '
          f'Unique maximum {sum(ranks[central::modulus])}, residue {central} modulo {modulus}.')


if __name__ == '__main__':
    verify(Path(__file__).with_name('d3-square-100.json.gz'))
