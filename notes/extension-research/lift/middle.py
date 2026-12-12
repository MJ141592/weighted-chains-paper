# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy>=2", "ortools>=9.12", "scipy>=1.15"]
# ///
"""Sharp upper bounds with a whole middle rank, for n=5, k=2.

Run 'uv run middle.py'. The covering argument is independent of the lift.
The floating point solver only suggests weights for an integer check.
"""

import warnings
from itertools import combinations_with_replacement

import numpy as np
from scipy.optimize import OptimizeWarning, linprog
from scipy.sparse import coo_matrix

from challenge import layer, mass, parts


def cap_bound(s, target):
    # The large digits a <= b <= c are fixed first. Since their sum is
    # at most s, the two small digits can be anything between 0 and a.
    words = [pair + triple for r in range(s + 1) for triple in parts(3, s, r)
             for pair in combinations_with_replacement(range(triple[0] + 1), 2)]
    index = {x: i for i, x in enumerate(words)}
    weights = np.array([mass(x) for x in words], dtype=np.int64)

    # A vertex is a sorted frozen triple and a sorted active pair. Along
    # every path only the active pair changes, by upward unit steps.
    vertices = {}
    labels = []
    for r in range(s + 1):
        for fixed in parts(3, s, r):
            for pair in combinations_with_replacement(range(s + 1), 2):
                x = tuple(sorted(fixed + pair))
                if x in index:
                    vertices[fixed, pair] = len(labels)
                    labels.append(index[x])
    boundary = len(vertices)
    edges = []
    for (fixed, (a, b)), i in vertices.items():
        if b == 0:
            edges.append((boundary, i))
        edges.append((i, boundary))
        for pair in ((a + 1, b), (a, b + 1)):
            if (fixed, pair) in vertices:
                edges.append((i, vertices[fixed, pair]))
    tail, head = np.array(edges).T
    m = len(edges)

    def incidence(rows, count):
        matrix = coo_matrix((np.ones(m, dtype=np.int64), (rows, np.arange(m))),
                            shape=(count + 1, m))
        return matrix.tocsr()[:count]

    imbalance = incidence(tail, boundary) - incidence(head, boundary)
    coverage = incidence(np.array(labels + [len(words)])[head], len(words))
    start = tail == boundary
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", message="Unrecognized options.*run_crossover",
                                category=OptimizeWarning)
        result = linprog(start.astype(float), A_ub=-coverage, b_ub=-weights,
                         A_eq=imbalance, b_eq=np.zeros(boundary), method="highs-ipm",
                         options={"run_crossover": "off"})
    if not result.success:
        raise RuntimeError(result.message)

    # Split the boundary into a source and a sink. After rounding, start
    # new paths at positive imbalances and end paths at negative ones.
    # Count only original incoming flow towards coverage, then add singletons.
    scale = 10**7
    flow = np.maximum(0, np.rint(result.x * scale)).astype(np.int64)
    assert int(flow.min()) >= 0 and sum(map(int, flow)) < 2**62
    starts = sum(map(int, flow[start]))
    repairs = sum(map(int, np.maximum(imbalance @ flow, 0)))
    deficits = sum(map(int, np.maximum(weights * scale - coverage @ flow, 0)))
    excess = starts + repairs + deficits - target * scale
    assert 0 <= excess < scale, (s, excess)
    print(f"s = {s}   upper bound {target:,} + {excess}/{scale}", flush=True)


def example(d):
    # Use the upper middle for odd d. The opposite tail is then one rank
    # smaller and can be left as the original rank.
    c = (5*d + 1) // 2
    s = c - 2*d - 1
    old = layer(5, d, s)
    keep = sum(mass(x) for x in parts(5, d, s) if x[2] == 0 or x[-1] >= s-5)

    def shift(j):
        return sum(mass(x) for x in parts(5, d, s+j)
                   if x[1] > 0 and sum(x[:3]) > j and x[-1] <= s-6)

    lost = sum(mass(x + (d, d)) for x in parts(3, d, s+1) if x[0] >= 2 and x[2] <= s-6)
    copies = 2 if d % 2 == 0 else 1
    fixed = layer(5, d, c) + (layer(5, d, s-1) if d % 2 else 0)
    whole = fixed + copies * (keep + shift(1))
    proposed = fixed + copies * (keep + shift(2) - lost)
    assert keep + shift(1) == {17: 5995, 27: 32490}[s]
    assert proposed > whole
    print(f"d = {d}   residue {fixed + copies*old:,}   whole middle {whole:,}"
          f"   proposed {proposed:,}")


if __name__ == "__main__":
    for s, target in [(16, 4845), (17, 5995), (27, 32490)]:
        cap_bound(s, target)
    for d in [35, 36, 56]:
        example(d)
