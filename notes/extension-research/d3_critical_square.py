"""Check the positive path and two-vertex clique cover at (n,k)=(81,9).

Run with Python 3. The compressed witness contains integer numerators of
full-fibre weights. The central residuals are filled by an exact integer flow.
"""
import gzip
import json
from math import comb, lcm
from pathlib import Path

from d3_first_diagonal import full_support, multiplicity, rank, rank_sizes, types
from d3_phase_exchange import Flow


def central_completion(left, right):
    """Match equal masses on the two central residues by actual clique edges."""
    total = sum(left.values())
    if min(left.values()) < 0 or min(right.values()) < 0 or total != sum(right.values()):
        raise ValueError("invalid central residuals")
    src = {t: j for j, t in enumerate(left, 2)}
    dst = {u: j for j, u in enumerate(right, 2 + len(src))}
    network = Flow(2 + len(src) + len(dst))
    for t, demand in left.items():
        network.add(0, src[t], demand)
    for u, demand in right.items():
        network.add(dst[u], 1, demand)
    for t, vertex in src.items():
        for digit, amount in enumerate((1, 1, 1, 9)):
            if t[digit] < amount:
                continue
            u = list(t)
            u[digit] -= amount
            u[(digit + 1) % 4] += amount
            network.add(vertex, dst[tuple(u)], total + 1)
    if network.maximum(0, 1, total) != total:
        raise ValueError("the two central residues cannot be filled exactly")


def verify():
    n, k, modulus = 81, 9, 28
    with gzip.open(Path(__file__).with_name('d3-critical-square-81.json.gz'), 'rt') as source:
        data = json.load(source)
    den = data['den']
    outside = list(types(n - k))
    mu = dict(zip((z for z in outside if z <= z[::-1]), data['values'], strict=True))
    if type(den) is not int or den <= 0 or any(type(w) is not int or w <= 0 for w in mu.values()):
        raise ValueError("nonpositive fibre weight")
    width = rank_sizes(k)
    full_support(k, width)
    common = lcm(*width)
    target = 2 * comb(n, k) * common * den
    active = [(u, common // width[rank(u)]) for u in types(k)]
    weight = {z: mu[min(z, z[::-1])] *
              (width[(9 - rank(z)) % modulus] + width[(10 - rank(z)) % modulus])
              for z in outside}
    choose = [[comb(a, i) for i in range(k + 1)] for a in range(n + 1)]
    left, right = {}, {}
    for t in types(n):
        if t > t[::-1]:
            continue
        a, b, c, d = t
        received = 0
        for (i, j, l, h), inverse_width in active:
            if i <= a and j <= b and l <= c and h <= d:
                ways = choose[a][i] * choose[b][j] * choose[c][l] * choose[d][h]
                received += ways * inverse_width * weight[a-i, b-j, c-l, d-h]
        phase = rank(t) % modulus
        if phase in (9, 10):
            u = t if phase == 9 else t[::-1]
            left[u] = right[u[::-1]] = (target - received) * multiplicity(t)
        elif received <= target:
            raise ValueError(f"insufficient coverage at {t}")
    central_completion(left, right)
    phases = [0] * modulus
    for r, size in enumerate(rank_sizes(n)):
        phases[r % modulus] += size
    if [i for i, size in enumerate(phases) if size == max(phases)] != [9, 10]:
        raise ValueError("incorrect peak phases")
    print(f"All {comb(n+3, 3)} word types verified, maximum {phases[9]}, phases 9 and 10.")


if __name__ == '__main__':
    verify()
