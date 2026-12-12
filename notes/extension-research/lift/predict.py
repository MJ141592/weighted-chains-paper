# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy>=2.0", "ortools>=9.12"]
# ///
"""Compute a heaviest antichain in the conjectured order, using integer cuts.

Run "uv run predict.py n k d" or append --list to print the sorted words.
The result is a LOWER bound for the original problem. See the accompanying
note for the equivalence of this algorithm to the stacked copies construction.
"""

import argparse
from itertools import combinations_with_replacement
from math import comb

import numpy as np
from ortools.graph.python import max_flow


def types(n, d):
    """Sorted words and their multinomial weights, in lexicographic order."""
    count = comb(n + d, n)
    if count * 2 + 2 >= 2**31 or (d + 1) ** n >= 2**63 - 1:
        raise ValueError("Instance too large for the integer flow implementation")
    words = np.fromiter(combinations_with_replacement(range(d + 1), n),
                        dtype=(np.min_scalar_type(d), n), count=count)
    weight = np.ones(count, dtype=np.int64)
    run = np.ones(count, dtype=np.int32)
    for i in range(1, n + 1):
        end = words[:, i] != words[:, i - 1] if i < n else np.ones(count, dtype=bool)
        # Insert the final run into a permutation of the prefix.
        choose = np.array([comb(i, j) for j in range(i + 1)], dtype=np.int64)
        weight[end] *= choose[run[end]]
        run[end] = 0
        run += 1
    assert int(weight.sum()) == (d + 1) ** n
    return words, weight


def transitions(words, k, d):
    """Yield batches of edges (tail, head, cost). Cost counts changes of copy.

    Index of x is N-1-sum_i binom(d-x[i]+n-1-i,n-i), by counting larger
    words. This avoids a hash table containing millions of Python tuples.
    """
    count, n = words.shape
    ids = np.arange(count, dtype=np.int32)
    for i in range(n):
        digit = words[:, i]
        tail = ids[digit < (words[:, i + 1] if i < n - 1 else d)]
        delta = np.array([comb(d - 1 - v + n - 1 - i, n - 1 - i)
                          for v in range(d)] + [0], dtype=np.int32)
        yield tail, tail + delta[digit[tail]], 0

    # At a change of copy, reset k copies of d to zero. Raising the chosen
    # digits to d first and raising from zero afterwards permits every drop.
    tail = ids[words[:, n - k] == d]
    first = count - 1 - sum(comb(d + n - i - 1, n - i) for i in range(k))
    head = np.full(len(tail), first, dtype=np.int32)
    for i in range(k, n):
        lookup = np.array([comb(d - v + n - i - 1, n - i)
                           for v in range(d + 1)], dtype=np.int32)
        head -= lookup[words[tail, i - k]]
    assert np.all(words[head, :k] == 0)
    assert np.array_equal(words[head, k:], words[tail, :n - k])
    yield tail, head, 1


def step(words, weight, k, d, before, after):
    """Raise a closed set of tight inequalities by one, or certify optimality."""
    count = len(weight)
    source, sink = 2 * count, 2 * count + 1
    graph = max_flow.SimpleMaxFlow()
    total = int(weight.sum())

    def imply(a, b):
        graph.add_arcs_with_capacity(a, b, np.full(len(a), total + 1, dtype=np.int64))

    ids = np.arange(count, dtype=np.int32)
    for start in range(0, count, 500_000):
        i = ids[start:start + 500_000]
        graph.add_arcs_with_capacity(np.full_like(i, source), count + i, weight[i])
        graph.add_arcs_with_capacity(i, np.full_like(i, sink), weight[i])
    assert np.all((before <= after) & (after <= before + 1))
    same = ids[before == after]
    imply(same, count + same)
    for tail, head, cost in transitions(words, k, d):
        slack = before[head] + cost - after[tail]
        assert np.all(slack >= 0)
        tight = slack == 0
        imply(count + tail[tight], head[tight])

    if graph.solve(source, sink) != graph.OPTIMAL:
        raise RuntimeError("Max flow failed")
    gain = total - graph.optimal_flow()
    if gain:
        cut = np.zeros(2 * count + 2, dtype=np.int32)
        cut[graph.get_source_side_min_cut()] = 1
        before += cut[:count]
        after += cut[count:2 * count]
    return gain


def predict(n, k, d, verbose=False):
    if not (1 <= k <= n and d >= 1):
        raise ValueError("Expected 1 <= k <= n and d >= 1")
    words, weight = types(n, d)
    rank = words.sum(axis=1, dtype=np.int32)
    period = d * k + 1
    after = (rank - n * d // 2) // period
    before = (rank - n * d // 2 - 1) // period
    size = int(weight @ (after - before))
    if verbose:
        print(f"Central residue  {size:,}", flush=True)
    while gain := step(words, weight, k, d, before, after):
        size += gain
        if verbose:
            print(f"Gain  {gain:,}", flush=True)
    chosen = after > before
    assert size == int(weight[chosen].sum())
    copies = after[chosen].max() - after[chosen]
    assert copies.max() <= (n - 1) // k
    return words[chosen], weight[chosen], copies


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("n", "k", "d"):
        parser.add_argument(name, type=int)
    parser.add_argument("--list", action="store_true", help="Print one line per type")
    args = parser.parse_args()
    points, weights, copies = predict(args.n, args.k, args.d, verbose=True)
    print(f"Prediction  {weights.sum():,}")
    ranks = points.sum(axis=1)
    print("Copy    Rank    Number of words")
    for copy, rank in sorted(set(zip(copies, ranks))):
        mass = weights[(copies == copy) & (ranks == rank)].sum()
        print(f"{copy:4d} {rank:7d} {mass:18,d}")
    if args.list:
        for x, copy in zip(points, copies):
            print(int(copy), *(int(v) for v in x))
