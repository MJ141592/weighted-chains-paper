"""Replay the labelled (144,12) clique certificate with Python's standard library.

Run python3 d3-square-twelve.py. The default archive is next to this file.
An optional positional argument selects a different copy of the archive.
"""

from collections import defaultdict
from gzip import open as open_gzip
from math import comb, factorial, lcm, prod
from pathlib import Path
import json
import sys

N, K = 144, 12
M = 3 * K + 1
C = (3 * N // 2) % M
FACTORIAL = [factorial(i) for i in range(N + 1)]


def types(n):
    for a in range(n + 1):
        for b in range(n - a + 1):
            for c in range(n - a - b + 1):
                yield a, b, c, n - a - b - c


def rank(t):
    return t[1] + 2 * t[2] + 3 * t[3]


def multiplicity(t):
    return FACTORIAL[sum(t)] // prod(FACTORIAL[i] for i in t)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def comparable_types(t, u):
    """Some coordinate labellings give a comparable pair at distance at most K."""
    if sum(map(min, zip(t, u))) < N - K:
        return False
    differences = [sum(t[:i]) - sum(u[:i]) for i in range(1, 4)]
    return min(differences) >= 0 or max(differences) <= 0


def face_incidence(rows, exterior, local):
    """Convolve the exterior and local masses using a carry-free integer digit."""
    digit_bits = (sum(exterior.values()) * sum(local.values())).bit_length() + 1
    digit_mask = (1 << digit_bits) - 1

    def pack(values):
        packed = defaultdict(int)
        for (a, b, c, _), value in values.items():
            packed[a, b] += value << (digit_bits * c)
        return packed

    left, right = pack(exterior), pack(local)
    coefficients = defaultdict(int)
    for (a, b), x in left.items():
        for (i, j), y in right.items():
            coefficients[a + i, b + j] += x * y
    mass = []
    for t in rows:
        a, b, c, _ = t
        value = (coefficients[a, b] >> (digit_bits * c)) & digit_mask
        mass.append(value * (1 + (t != t[::-1])))
    return mass


def verify(path):
    with open_gzip(path, 'rt') as source:
        data = json.load(source)
    denominator = data['denominator']
    require(type(denominator) is int and denominator > 0, 'positive integer denominator')
    rows = [t for t in types(N) if t <= t[::-1]]
    exteriors = [z for z in types(N - K) if z <= z[::-1]]
    index = {v: i for i, t in enumerate(rows) for v in (t, t[::-1])}
    require(len(index) == comb(N + 3, 3), 'complete type enumeration')
    sizes = [multiplicity(t) * (1 + (t != t[::-1])) for t in rows]
    central = [rank(t) % M == C for t in rows]

    local_types = list(types(K))
    widths = [0] * M
    for u in local_types:
        widths[rank(u)] += multiplicity(u)
    common = lcm(*widths)
    local = {u: multiplicity(u) * (common // widths[rank(u)]) for u in local_types}
    faces = data['face']
    require(len(faces) == len(exteriors), 'one multiplier per exterior orbit')
    exterior = {}
    for z, price in zip(exteriors, faces):
        require(type(price) is int and price >= 0, 'nonnegative integer face price')
        for v in (z, z[::-1]):
            exterior[v] = price * multiplicity(v) * widths[(C - rank(v)) % M]
    mass = face_incidence(rows, exterior, local)

    def valid_index(i):
        return type(i) is int and 0 <= i < len(rows)

    for i, j, price in data['pairs']:
        require(valid_index(i) and valid_index(j), 'pair type indices')
        require(type(price) is int and price > 0, 'positive integer pair price')
        require(not central[i] and central[j], 'pair meets central residue once')
        t, u = rows[i], rows[j]
        require(comparable_types(t, u) or comparable_types(t, u[::-1]), 'pair geometry')
        value = common * price * min(sizes[i], sizes[j])
        mass[i] += value
        mass[j] += value

    for i, moves, price in data['paths']:
        require(type(i) is int and 0 <= i < len(exteriors), 'path exterior index')
        require(type(price) is int and price > 0, 'positive integer path price')
        require(type(moves) is str and len(moves) == M - 1, 'path length')
        z = exteriors[i]
        u = [K, 0, 0, 0]
        visited = []
        for step in range(M):
            t = tuple(x + y for x, y in zip(z, u))
            visited.append(index[t])
            if step < M - 1:
                move = moves[step]
                require(move in '012', 'path move')
                digit = int(move)
                require(u[digit] > 0, 'active digit is available')
                u[digit] -= 1
                u[digit + 1] += 1
        center = visited[(C - rank(z)) % M]
        require(central[center] and sum(central[j] for j in visited) == 1,
                'path meets central residue once')
        value = common * price * sizes[center]
        for j in visited:
            mass[j] += value

    candidate = 0
    least_outside = None
    least_central = None
    for size, is_central, received in zip(sizes, central, mass):
        target = denominator * common * size
        if is_central:
            slack = target - received
            require(slack >= 0, 'central incidence exceeds one')
            candidate += size
            if least_central is None or slack * least_central[1] < target * least_central[0]:
                least_central = slack, target
        else:
            excess = received - target
            require(100000 * excess >= target, 'outside incidence below 1 + 1/100000')
            if least_outside is None or excess * least_outside[1] < target * least_outside[0]:
                least_outside = excess, target

    print(f'Verified {len(index):,} word types in {len(rows):,} reflection orbits.')
    print(f'Central reflection orbits {sum(central):,}.')
    print(f'Positive face multipliers {sum(p > 0 for p in faces):,}, '
          f'pairs {len(data["pairs"]):,}, paths {len(data["paths"]):,}.')
    print(f'Least outside excess {least_outside[0] / least_outside[1]:.12g}.')
    print(f'Least central slack {least_central[0] / least_central[1]:.12g}.')
    print(f'Unique maximum A_{C} has cardinality {candidate}.')


if __name__ == '__main__':
    default_archive = Path(__file__).with_name('d3-square-144.json.gz')
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else default_archive)
