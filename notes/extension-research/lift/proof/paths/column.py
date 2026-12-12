"""Verify the stack and three-residue results for d = 3, k = 12.

Run from this directory with Python 3.10 or higher. See column.md.
Only the standard library and the small table column.json are needed.
"""

import json
from fractions import Fraction
from functools import cache
from math import lcm
from pathlib import Path
from sys import argv

from four import mass, matching, rank, types

K = 12
R = 3 * K
M = R + 1
Q = 72
L = Q - (R - 1)


def move(t, i, direction=1):
    u = list(t)
    amount = direction * (K if i == 3 else 1)
    u[i] -= amount
    u[(i + 1) % 4] += amount
    return tuple(u)


def circulation(weights, shift=0, exact=False, positive=False, edits=()):
    """Also enforce compatibility of both ordinary steps next to each reset."""
    n = sum(next(iter(weights)))
    assert all(sum(t) == n and type(w) is int and w >= 0 for t, w in weights.items())
    assert len(weights) == (n + 3) * (n + 2) * (n + 1) // 6
    center, parity = divmod(3 * n + shift, 2)
    mass = {t: 12800 * w for t, w in weights.items()}
    left = mass.copy()
    right = mass.copy()
    bypass = {t for t in mass if not exact and (rank(t) - center) % M > parity}
    groups = [[] for _ in range(M)]
    edges = [[] for _ in range(M)]
    limits = {}
    overrides = {tuple(t): y for t, y in edits}
    assert len(overrides) == len(edits)
    for t in weights:
        j = rank(t) % M
        groups[j].append(t)
        for i in range(3):
            if t[i]:
                u = move(t, i)
                edges[j].append((t, u))
                # At the two extreme words the only ordinary edge is
                # already paid for by the mandatory reset neighbour.
                if positive and t[0] != n and u[3] != n:
                    left[t] -= 1
                    right[u] -= 1
        if t[3] < K:
            continue
        u = move(t, 3)
        z = move(t, 2, -1)
        w = move(u, 0)
        # Reserve f(z,t) and f(u,w) at least the cap on f(t,u).
        bound = min(mass[z], mass[t], mass[u], mass[w])
        distance = min(10 * t[2] + 7 * t[1] + 4 * t[0], 10 * u[1] + 7 * u[2] + 4 * u[3])
        cap = (1000 * n * bound) // (1000 * n + 85 * distance)
        if t in overrides:
            cap = overrides.pop(t) * bound
        assert type(cap) is int and int(positive) <= cap <= bound
        left[z] -= cap
        right[t] -= cap
        left[u] -= cap
        right[w] -= cap
        left[t] -= int(positive)
        right[u] -= int(positive)
        limits[t, u] = cap - int(positive)
        edges[j].append((t, u))
        # Extra flow along the whole z,t,u,w path is allowed when
        # both internal throughputs can increase.
        if t in bypass and u in bypass:
            edges[rank(z) % M].append((z, w))
    assert not overrides
    for t in bypass:
        increase = max(0, -left[t], -right[t])
        left[t] += increase
        right[t] += increase
    assert min(left.values()) >= 0 and min(right.values()) >= 0
    if exact:
        for j, group in enumerate(groups):
            matching(
                {t: left[t] for t in group},
                {u: right[u] for u in groups[(j + 1) % M]},
                edges[j],
                limits=limits,
            )
    else:
        matching(left, right, (e for row in edges for e in row), bypass, limits)


def small_dimensions():
    for n in range(K, Q):
        circulation({t: mass(t) for t in types(n)}, positive=True)
        print("Verified stack and triples in dimension", n, flush=True)


def neighbours(i):
    for j in range(abs(i - 3), min(i + 3, 2 * (R - 1) - i - 3) + 1, 2):
        yield j, (i + 3 - j) // 2


# Pack four exponents into a base-(Q+1) integer. We add monomials
# only when the resulting degree is at most Q, so there are no carries.
UNITS = tuple((Q + 1) ** i for i in range(4))


def index(t):
    return sum(a * b for a, b in zip(t, UNITS))


def exponents(key):
    return tuple((key // v) % (Q + 1) for v in UNITS)


def determinant():
    """Return the coefficients of det(sI-H) in descending powers of s."""
    rows = [
        [(1 << i, 0)] + [(1 << j, UNITS[d]) for j, d in neighbours(i)] for i in range(R)
    ]

    @cache
    def expand(columns):
        if not columns:
            return {0: 1}
        i = R - columns.bit_count()
        if (columns & -columns).bit_length() - 1 < i - 3:
            return {}
        result = {}
        for bit, key in rows[i]:
            if columns & bit:
                # Laplace sign and the minus sign in every entry of -H.
                sign = (-1) ** ((columns & (bit - 1)).bit_count() + (key != 0))
                for a, b in expand(columns ^ bit).items():
                    result[a + key] = result.get(a + key, 0) + sign * b
        return {a: b for a, b in result.items() if b}

    out = [{} for _ in range(R + 1)]
    for a, b in expand((1 << R) - 1).items():
        out[sum(exponents(a))][a] = b
    expand.cache_clear()
    return out


def add_shift(dest, src, shift):
    for key, value in src.items():
        dest[key + shift] = dest.get(key + shift, 0) + value


def column():
    """Compute adj(sI-H) e_0 and substitute S for s by Horner's rule."""
    coeffs = determinant()
    v = [{} for _ in range(R)]
    F = [{} for _ in range(R)]
    D = {}
    for j, coeff in enumerate(coeffs):
        b = [{} for _ in range(R)]
        b[0].update(coeff)
        for row in range(R):
            for col, digit in neighbours(row):
                add_shift(b[row], v[col], UNITS[digit])
        v = b
        new = coeff.copy()
        for u in UNITS:
            add_shift(new, D, u)
        D = new
        if j < R:
            for row in range(R):
                new = v[row].copy()
                for u in UNITS:
                    add_shift(new, F[row], u)
                F[row] = new
        else:
            assert all(not any(row.values()) for row in v)

    def unpack(poly, n):
        assert all(sum(exponents(key)) == n for key in poly)
        return {t: poly.get(index(t), 0) for t in types(n)}

    return [unpack(f, R - 1) for f in F], unpack(D, R)


def solve(matrix):
    """Exact elimination on a consistent system with a unique solution."""
    a = [list(map(Fraction, row)) for row in matrix]
    n = len(a[0]) - 1
    for j in range(n):
        i = next(i for i in range(j, len(a)) if a[i][j])
        a[j], a[i] = a[i], a[j]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(len(a)):
            if i != j and a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    assert all(not any(row) for row in a[n:])
    return [row[-1] for row in a[:n]]


def budgets(F):
    """Find the total frozen weights making the remainder exactly balanced."""
    system = [[0] * (R // 2) + [1, 0] for _ in range(M)]
    for i in range(1, R, 2):
        frozen_rank = (3 * L - i) // 2
        for t, w in F[i].items():
            system[(frozen_rank + rank(t)) % M][i // 2] += w
    for t in types(Q):
        system[rank(t) % M][-1] += mass(t)
    sol = solve(system)
    assert min(sol) > 0
    den = lcm(*(x.denominator for x in sol))
    return den, {2 * i + 1: int(x * den) for i, x in enumerate(sol[:-1])}


def frozen(i, total):
    weights = {}
    for t in types(L):
        a, b, c, d = t
        if b and c and 2 * rank(t) == 3 * L - i:
            weights[t] = mass(t) * (b * c) ** 3 * 17 ** (b + c) * 20 ** (a + d)
    scale = sum(weights.values())
    out = {t: w * total // scale for t, w in weights.items()}
    out[max(weights, key=weights.get)] += total - sum(out.values())
    assert min(out.values()) >= 0 and sum(out.values()) == total
    return out


def remainder(F):
    den, costs = budgets(F)
    raw = {}
    for i, total in costs.items():
        poly = [(index(t), w) for t, w in F[i].items() if w]
        for t, w in frozen(i, total).items():
            a = index(t)
            for b, v in poly:
                raw[a + b] = raw.get(a + b, 0) + w * v
    assert all(sum(exponents(a)) == Q for a in raw)
    residual = {}
    for t in types(Q):
        full = 2 * den * mass(t)
        value = full - raw.get(index(t), 0) - raw.get(index(t[::-1]), 0)
        assert 80 * value > full
        residual[t] = value
    return residual


def transfer():
    F, D = column()
    circulation(D, exact=True)
    print("Verified the determinant.", flush=True)
    edits = json.loads(Path(__file__).with_suffix(".json").read_text())
    assert len(edits) == R
    for i, f in enumerate(F):
        circulation(f, shift=i, edits=edits[i])
    print("Verified all 36 entries of the column.", flush=True)
    T = remainder(F)
    circulation(T, exact=True, positive=True)
    print("Verified the strictly positive remainder and all its flows.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    if argv[1:] not in ([], ["--transfer"], ["--small"]):
        raise SystemExit("Usage: python3 column.py [--transfer | --small]")
    if argv[1:] != ["--small"]:
        transfer()
    if argv[1:] != ["--transfer"]:
        small_dimensions()
