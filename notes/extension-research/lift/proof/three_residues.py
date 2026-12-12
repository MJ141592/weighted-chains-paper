# /// script
# requires-python = ">=3.11"
# dependencies = ["ortools>=9.12"]
# ///
"""Verify the matching criterion in three-residues.md using integer arithmetic."""

import argparse
from collections import Counter
from math import comb, factorial, prod

from ortools.graph.python import max_flow


def types(n, d, total, low=0):
    """Sorted words with the given sum, one per coordinate-permutation orbit."""
    if n == 1:
        if low <= total <= d:
            yield (total,)
        return
    for a in range(max(low, total - (n - 1) * d), min(d, total // n) + 1):
        for suffix in types(n - 1, d, total - a, a):
            yield (a,) + suffix


def weight(t):
    return factorial(len(t)) // prod(factorial(m) for m in Counter(t).values())


def neighbours(x, k, d):
    """A unit increase or, on the special middle words, a reset."""
    for i, a in enumerate(x):
        if a < d and (i + 1 == len(x) or x[i + 1] > a):
            yield x[:i] + (a + 1,) + x[i + 1:]
    if x.count(d) == k and x[0] > 0:
        yield (0,) * k + x[:-k]


def matching(left, right, k, d, *, saturate):
    """Return the weight of a maximum independent set, checking a primal and dual."""
    vertices = left + right
    split = len(left)
    source = len(vertices)
    sink = source + 1
    target = {x: i for i, x in enumerate(right, split)}
    assert len(target) == len(right)
    mass = [weight(x) for x in vertices]
    if not right and not saturate:
        return sum(mass)
    infinity = sum(mass) + 1
    assert infinity < 2**63
    graph = max_flow.SimpleMaxFlow()
    for i, a in enumerate(mass):
        if i < split:
            graph.add_arc_with_capacity(source, i, a)
        else:
            graph.add_arc_with_capacity(i, sink, a)
    for i, x in enumerate(left):
        for y in neighbours(x, k, d):
            if y in target:
                graph.add_arc_with_capacity(i, target[y], mass[i] if saturate else infinity)
    if graph.solve(source, sink) != graph.OPTIMAL:
        raise RuntimeError("No flow solution")

    # Verify a fractional matching directly on the orbit edges. No assumption
    # on the solver's optimality or integrality is needed for this step.
    used = [0] * len(vertices)
    for e in range(source, graph.num_arcs()):
        a = graph.flow(e)
        assert a >= 0
        used[graph.tail(e)] += a
        used[graph.head(e)] += a
    assert all(a <= b for a, b in zip(used, mass))
    if saturate:
        deficit = sum(mass[:split]) - sum(used[:split])
        if deficit:
            raise ValueError(f"k={k}, d={d}   matching short by {deficit:,}")
        return

    # For Q also check that the proposed independent set has the upper-bound size.
    cut = set(graph.get_source_side_min_cut())
    chosen = {i for i in range(source) if (i in cut) == (i < split)}
    for i, x in enumerate(left):
        if i in chosen:
            assert all(target.get(y) not in chosen for y in neighbours(x, k, d))
    width = sum(mass[i] for i in chosen)
    assert width == sum(mass) - sum(used[:split])
    return width


def verify(k, d):
    if k < 2 or d < 6 or d % 2:
        raise ValueError("Expected k >= 2 and even d >= 6")
    n = 2 * k + 1
    a = d // 2
    r = n * a
    lower = list(types(n, d, a - 1))
    left = [x for x in types(n, d, a - 2) if x.count(0) <= k]
    right = [x for x in lower if x.count(0) <= k]
    left.extend(x for x in types(n, d, r - 1) if x.count(d) < k or x[0] > 0)
    centre = 0
    for x in types(n, d, r):
        centre += weight(x)
        if x.count(0) < k and (x.count(d) < k or x[0] > 0):
            right.append(x)
    matching(left, right, k, d, saturate=True)
    top = [x for x in types(n, d, a) if x.count(0) < k]
    width = matching(lower, top, k, d, saturate=False)
    gain = 2 * (width - comb(a + n - 2, n - 1))
    print(f"k={k} d={d}   matching OK   width(Q)={width:,}   "
          f"maximum={centre + 2 * width:,}   gain={gain:,}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that certificate checks are enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, nargs="*", help="an optional pair k d")
    args = parser.parse_args()
    if not args.case:
        for k, start, stop in [(2, 34, 66), (3, 6, 30), (4, 6, 20), (5, 6, 14)]:
            for d in range(start, stop + 1, 2):
                verify(k, d)
    elif len(args.case) == 2:
        verify(*args.case)
    else:
        parser.error("pass k d or omit both")
