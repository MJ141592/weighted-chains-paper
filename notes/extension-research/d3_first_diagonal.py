"""Verify four-letter fibre covers over the rationals (requires python-flint).

The JSON stores square systems defining the witnesses. All inequalities and the
objective are rechecked. No optimizer, approximate coefficients or tolerances
are involved. By default check n = 2k+1. Use --squares to check n = k².
"""
import argparse
import json
from math import comb, factorial, lcm, prod
from pathlib import Path


def types(n):
    for zeros in range(n + 1):
        for ones in range(n - zeros + 1):
            for twos in range(n - zeros - ones + 1):
                yield zeros, ones, twos, n - zeros - ones - twos


def rank(t):
    return t[1] + 2 * t[2] + 3 * t[3]


def multiplicity(t):
    return factorial(sum(t)) // prod(factorial(a) for a in t)


def rank_sizes(n):
    levels = [1]
    for _ in range(n):
        levels = [sum(levels[max(0, r - 3):r + 1]) for r in range(len(levels) + 3)]
    return levels


def full_support(k, levels):
    """Check every possible distinguished-coordinate upward edge has positive flow."""
    lower = rank_sizes(k - 1)

    def count(r):
        return lower[r] if 0 <= r < len(lower) else 0

    for r in range(3 * k):
        cross = 0
        for j in range(4):
            row = count(r - j) * levels[r + 1]
            cross += row - count(r + 1 - j) * levels[r]
            if not 0 <= cross <= row or (j == 3 and cross != 0):
                raise ValueError(f'invalid coupling at local rank {r}, digit {j}')
            if j < 3 and row and cross == 0:
                raise ValueError(f'zero flow on a local cover at rank {r}, digit {j}')


def complete_weights(rows, size, scale, witness):
    """Recover positive fibre weights from a square system over the integers."""
    from flint import fmpz_mat
    if isinstance(witness, dict):
        # Fix most coefficients to dyadic rationals and solve for the remaining
        # columns using equality constraints on the central ranks.
        columns = witness['cols']
        selected = witness['rows']
        fixed = witness['fixed']
        dyadic = 2**witness['shift']
        if (len(fixed) != size or len(selected) != len(columns)
                or len(set(columns)) != len(columns) or len(set(selected)) != len(selected)
                or any(not 0 <= j < size for j in columns)
                or any(not 0 <= i < len(rows) for i in selected)):
            raise ValueError('invalid dyadic certificate')
        index = {col: j for j, col in enumerate(columns)}
        lhs, rhs = [], []
        for i in selected:
            row = [0] * len(columns)
            value = scale * dyadic
            for col, coeff in rows[i].items():
                if col in index:
                    row[index[col]] = coeff
                else:
                    value -= coeff * fixed[col]
            lhs.append(row)
            rhs.append([value])
        solution = fmpz_mat(lhs).solve(fmpz_mat(rhs))
        factor = lcm(*(int(solution[j, 0].q) for j in range(len(columns))))
        numerators = [v*factor for v in fixed]
        for j, col in enumerate(columns):
            value = solution[j, 0]
            numerators[col] = int(value.p) * (factor // int(value.q))
        return dyadic*factor, numerators

    if len(set(witness)) != size + 1 or len(witness) != size + 1:
        raise ValueError('incorrect basis size')
    lhs, rhs = [], []
    for i in witness:
        row = [0] * (size + 1)
        if 0 <= i < len(rows):
            for j, value in rows[i].items():
                row[j] = value
            value = scale
        elif len(rows) <= i < len(rows) + size:
            row[i - len(rows)], row[-1] = 1, -1
            value = 0
        else:
            raise ValueError('invalid basis row')
        lhs.append(row)
        rhs.append([value])
    solution = fmpz_mat(lhs).solve(fmpz_mat(rhs))
    den = lcm(*(int(solution[j, 0].q) for j in range(size)))
    num = [int(solution[j, 0].p) * (den // int(solution[j, 0].q)) for j in range(size)]
    return den, num


def reflected_weights(rows, population, outside, scale, levels, lower, upper, witness):
    """Unpack a solution symmetric under digit reflection before the full check."""
    modulus = len(levels)
    representatives = list(dict.fromkeys(min(z, z[::-1]) for z in outside))
    ids = {z: i for i, z in enumerate(representatives)}
    columns = [ids[min(z, z[::-1])] for z in outside]
    low = [levels[(lower-rank(z)) % modulus] for z in outside]
    high = [levels[(upper-rank(z)) % modulus] for z in outside]
    folded = []
    for t, row in zip(population, rows):
        if t > t[::-1]:
            continue
        coefficients = {}
        for j, weight in row.items():
            quotient, remainder = divmod(weight, low[j])
            if remainder:
                raise ValueError('nonintegral local multiplicity')
            col = columns[j]
            coefficients[col] = coefficients.get(col, 0) + quotient*(low[j]+high[j])
        folded.append(coefficients)
    den, num = complete_weights(folded, len(representatives), 2*scale, witness)
    factor = lcm(*(2*a for a in low))
    expanded = [num[col]*(a+b)*(factor//(2*a)) for col, a, b in zip(columns, low, high)]
    return den*factor, expanded


def verify(k, basis, n=None):
    if n is None:
        n = 2*k + 1
    modulus = 3 * k + 1
    lower = 3*n // 2 % modulus
    upper = (3*n + 1) // 2 % modulus
    central = {lower, upper}
    choose = comb(n, k)
    levels = rank_sizes(k)
    full_support(k, levels)
    population = list(types(n))
    outside = list(types(n - k))
    active = list(types(k))
    index = {t: i for i, t in enumerate(outside)}
    size = len(outside)
    scale = choose * lcm(*levels)
    rows = []
    for t in population:
        row = {}
        for u in active:
            z = tuple(a - b for a, b in zip(t, u))
            if min(z) < 0:
                continue
            ways = prod(comb(a, b) for a, b in zip(t, u))
            row[index[z]] = ways * levels[(lower - rank(z)) % modulus] * (
                scale // (choose * levels[rank(u)])
            )
        rows.append(row)

    if isinstance(basis, dict) and basis.get('form') == 'fibre':
        den, num = basis['den'], basis['values']
        if den <= 0 or len(num) != size:
            raise ValueError('invalid direct fibre certificate')
    elif isinstance(basis, dict) and basis.get('reflection'):
        den, num = reflected_weights(rows, population, outside, scale, levels, lower, upper, basis)
    else:
        den, num = complete_weights(rows, size, scale, basis)
    if min(num) <= 0:
        raise ValueError('a fibre weight is nonpositive')
    for t, row in zip(population, rows):
        value = sum(num[j] * a for j, a in row.items())
        if value < scale * den or (rank(t) % modulus in central and value != scale * den):
            raise ValueError(f'incorrect coverage at {t}')

    sums = [0] * modulus
    for r, count in enumerate(rank_sizes(n)):
        sums[r % modulus] += count
    if {r for r in range(modulus) if sums[r] == max(sums)} != central:
        raise ValueError('incorrect largest residues')
    cost = sum(multiplicity(z) * levels[(lower - rank(z)) % modulus] * a for z, a in zip(outside, num))
    if cost != den * sums[lower]:
        raise ValueError('incorrect total cost')
    print(f'k={k:2d}  n={n:2d}  positive types={size:3d}  maximum={sums[lower]}  residues={sorted(central)}',
          flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int, nargs='*')
    parser.add_argument('--squares', action='store_true', help='use n = k² certificates')
    args = parser.parse_args()
    filename = 'd3-square-bases.json' if args.squares else 'd3-first-diagonal-bases.json'
    with Path(__file__).with_name(filename).open() as handle:
        bases = json.load(handle)
    for k in args.k or sorted(map(int, bases)):
        n = k*k if args.squares else 2*k+1
        verify(k, bases[str(k)], n)
