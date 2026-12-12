# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy>=2", "ortools>=9.12", "scipy>=1.15"]
# ///
"""Try to beat the proposed antichains without assuming any symmetry or lift.

A successful run is an integer-checked chain cover, rounded to a strict
upper bound < candidate + 1. An unsuccessful LP would be inconclusive.
Use 'uv run challenge.py' for the quick cases, '--wide' for larger ones.
"""

import argparse
import warnings
from collections import Counter
from math import comb, factorial, prod

import numpy as np
from ortools.graph.python import max_flow
from scipy.optimize import OptimizeWarning, linprog
from scipy.sparse import coo_matrix


def parts(n, d, r, low=0):
    """Sorted words of rank r."""
    if n == 0:
        if r == 0:
            yield ()
        return
    for a in range(max(low, r - (n - 1) * d), min(d, r // n) + 1):
        for x in parts(n - 1, d, r - a, a):
            yield (a,) + x


def mass(x):
    return factorial(len(x)) // prod(factorial(i) for i in Counter(x).values())


def layer(n, d, r):
    return sum((-1)**i * comb(n, i) * comb(r - (d + 1)*i + n - 1, n - 1)
               for i in range(r // (d + 1) + 1))


def lower_side(n, k, d, s, width):
    """Choose a lower antichain, paying for every middle word it rules out.

    A selected x excludes a middle y if y can reach x in one change of
    copy. The least type reachable from y is b(y) = k zeros followed by
    its n-k smallest digits. Since sum(b(y)) >= s+1, all such tests lie
    inside the interval or above it. Use a cut to choose a down-set D.
    Its payoff is weight(max D) minus the cost of all y with b(y) in D.
    """
    words = [t for r in range(s, s + width + 1) for t in parts(n, d, r)]
    index = {t: i for i, t in enumerate(words)}
    count = len(words)
    source, sink = 2 * count, 2 * count + 1
    graph = max_flow.SimpleMaxFlow()
    infinity = 1 + sum(map(mass, words))
    middle = s + k * d + 1
    prices = {}
    for i, x in enumerate(words):
        graph.add_arc_with_capacity(source, i, mass(x))
        graph.add_arc_with_capacity(count + i, sink, mass(x))
        graph.add_arc_with_capacity(count + i, i, infinity)
        if sum(x) < s + width:
            for j, v in enumerate(x):
                if v < d and (j + 1 == n or v < x[j + 1]):
                    higher = x[:j] + (v + 1,) + x[j + 1:]
                    graph.add_arc_with_capacity(index[higher], count + i, infinity)
        if x[k - 1] == 0 and sum(x) > s:
            prices[i] = [x[k:] + u for u in parts(k, d, middle - sum(x), x[-1])]
            graph.add_arc_with_capacity(i, sink, sum(map(mass, prices[i])))
    if graph.solve(source, sink) != graph.OPTIMAL:
        raise RuntimeError("Cut failed")
    cut = set(graph.get_source_side_min_cut())
    add = {x for i, x in enumerate(words) if i in cut and count + i not in cut}
    omit = {x for i, group in prices.items() if i in cut for x in group}
    assert sum(map(mass, add)) - sum(map(mass, omit)) == infinity - 1 - graph.optimal_flow()
    return add, omit


def paths(k, d, ranks):
    """All sorted local chains on the requested ranks of a k-face."""
    chains = [(x,) for x in parts(k, d, ranks[0])]
    for r in ranks[1:]:
        targets = list(parts(k, d, r))
        links = {x: [y for y in targets if all(a <= b for a, b in zip(x, y))]
                 for x in {chain[-1] for chain in chains}}
        chains = [chain + (y,) for chain in chains for y in links[chain[-1]]]
    return chains


def certify(n, k, d, ranks, selected, target):
    """Cover each orbit by symmetrised k-face chains. Singleton repairs are legal."""
    reflect = n*d % 2 == 0 and set(ranks) == {n*d - r for r in ranks}
    index, weights, chosen = {}, [], []

    def register(x):
        y = tuple(d - v for v in x[::-1]) if reflect else x
        t = min(x, y)
        if t not in index:
            assert selected(x) == selected(y)
            index[t] = len(index)
            weights.append(mass(x) * (1 + (x != y)))
            chosen.append(selected(x))
        return index[t]

    columns = set()
    for outside in range((n - k) * d + 1):
        if reflect and 2 * outside > (n - k) * d:
            break
        local = [r - outside for r in ranks if outside <= r <= outside + k*d]
        if len(local) < 2:
            continue
        chains = paths(k, d, local)
        active = {x for chain in chains for x in chain}
        for fixed in parts(n - k, d, outside):
            idx = {x: register(tuple(sorted(fixed + x))) for x in active}
            for chain in chains:
                col = tuple(sorted(map(idx.__getitem__, chain)))
                hits = sum(chosen[i] for i in col)
                assert hits <= 1
                if hits:
                    columns.add(col)
    # Any orbit not met by these chains is covered by singletons.
    omitted = sum(layer(n, d, r) for r in ranks) - sum(weights)
    assert omitted >= 0
    assert omitted + sum(w for w, hit in zip(weights, chosen) if hit) == target
    columns.update((i,) for i, hit in enumerate(chosen) if hit)
    rows = np.fromiter((i for col in columns for i in col), dtype=np.int32)
    cols = np.repeat(np.arange(len(columns)), [len(col) for col in columns])
    matrix = coo_matrix((np.ones(len(rows), dtype=np.int64), (rows, cols)),
                        shape=(len(weights), len(columns))).tocsc()
    del columns, rows, cols
    w = np.array(weights, dtype=np.int64)
    z = np.array(chosen, dtype=bool)
    with warnings.catch_warnings():
        # SciPy forwards this solver-specific option to HiGHS.
        warnings.filterwarnings("ignore", message="Unrecognized options.*run_crossover",
                                category=OptimizeWarning)
        # Every column hits the proposed family exactly once. Hence the
        # sum of the variables is fixed. A nonzero constant objective makes
        # the relative stopping criterion faster on the largest example.
        large = matrix.shape[1] > 500_000
        cost = np.ones(matrix.shape[1]) if large else np.zeros(matrix.shape[1])
        options = {"run_crossover": "off"}
        if large:
            options["ipm_optimality_tolerance"] = 1e-5
        sol = linprog(cost, A_ub=-matrix[~z], b_ub=-w[~z],
                      A_eq=matrix[z], b_eq=w[z], method="highs-ipm",
                      options=options)
    if not sol.success:
        raise RuntimeError(sol.message)

    # Nothing numerical is trusted. Round the weights, then pay for any
    # shortfalls with singletons. Guard the sparse integer multiply too.
    scale = 10**7
    units = np.maximum(0, np.rint(sol.x * scale)).astype(np.int64)
    total = sum(map(int, units))
    assert int(units.min()) >= 0 and max(total * len(ranks), max(weights)*scale) < 2**63
    uncovered = np.maximum(w * scale - matrix @ units, 0)
    excess = total + sum(map(int, uncovered)) - (target - omitted) * scale
    assert 0 <= excess < scale, (excess, scale)
    print(f"  verified upper bound {target:,} + {excess}/{scale}", flush=True)


def test(n, k, d, inward=None, outward=0, radius=0):
    """Full cube, or both outer intervals and the central interval."""
    c, period = n*d // 2, k*d + 1
    baseline = sum(layer(n, d, r) for r in range(c % period, n*d + 1, period))
    if inward is None:
        ranks = list(range(n*d + 1))
        target = baseline

        def selected(x):
            return (sum(x) - c) % period == 0
    else:
        s, t = c - period, n*d - c - period
        assert 0 <= outward <= min(s, t) and max(s, t) < period
        assert inward + radius < period
        low, lost = lower_side(n, k, d, s, inward)
        high, other = lower_side(n, k, d, t, inward)
        # Every upper word beats every lower word in all n coordinates.
        assert max(x[-1] for x in low) + max(x[-1] for x in high) < d and n > 2*k
        high = {tuple(d - a for a in x[::-1]) for x in high}
        lost.update(tuple(d - a for a in x[::-1]) for x in other)
        target = layer(n, d, c) + sum(map(mass, low | high)) - sum(map(mass, lost))
        ranks = [*range(s - outward, s + inward + 1),
                 *range(c - radius, c + radius + 1),
                 *range(n*d - t - inward, n*d - t + outward + 1)]

        def selected(x):
            return x in low or x in high or (sum(x) == c and x not in lost)
    print((n, k, d), "full" if inward is None else ranks, "gain", target - baseline,
          flush=True)
    certify(n, k, d, ranks, selected, target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wide", action="store_true")
    args = parser.parse_args()
    for n, k, end in [(5, 2, 7), (6, 2, 6), (7, 2, 5), (7, 3, 4)]:
        for d in range(4, end + 1):
            test(n, k, d)
    for params in [(5, 2, 35, 4), (5, 2, 36, 4, 1), (5, 2, 56, 4),
                   (7, 3, 23, 5), (7, 3, 24, 5, 1), (9, 4, 22, 5, 1),
                   (9, 4, 24, 5, 1), (11, 5, 22, 5, 1)]:
        test(*params)
    if args.wide:
        for params in [(7, 3, 42, 4), (5, 2, 72, 4), (5, 2, 36, 3, 0, 1),
                       (5, 2, 56, 4, 0, 1)]:
            test(*params)
