"""Verify a four-letter cube clique cover on consecutive rank residues.

Only standard-library integer arithmetic is needed. A record stores a
starting type and subsequent unit moves or one batch move. Uniformly
permuting the coordinates lifts each record to labelled cliques.
"""
import argparse
import gzip
import json
from pathlib import Path

from d3_phase_exchange import Flow, rank_layers


def decode(key, n, k, width):
    start, moves = divmod(key, 4 ** (width - 1))
    a, rest = divmod(start, (n + 1) ** 2)
    b, c = divmod(rest, n + 1)
    path = [(a, b, c, n - a - b - c)]
    if min(path[0]) < 0:
        raise ValueError("invalid starting type")
    wrap = None
    for _ in range(width - 1):
        moves, digit = divmod(moves, 4)
        t = list(path[-1])
        if digit == 3:
            if wrap is not None:
                raise ValueError("second batch reset on the same clique")
            wrap = tuple(t[:3] + [t[3] - k])
        amount = k if digit == 3 else 1
        t[digit] -= amount
        t[(digit + 1) % 4] += amount
        if min(t) < 0:
            raise ValueError("move uses unavailable digits")
        path.append(tuple(t))
    if wrap is not None and any(x < z for t in path for x, z in zip(t, wrap)):
        raise ValueError("an exterior digit moves across the batch reset")
    return path


def verify(file):
    with gzip.open(file, "rt") as source:
        data = json.load(source)
    n, k, width = (data[key] for key in ("n", "k", "width"))
    if not 2 <= width <= k + 1 or not 2 <= k <= n:
        raise ValueError("invalid window parameters")
    modulus = 3 * k + 1
    center = 3 * n // 2
    first = center - (width - 1) // 2
    layers = rank_layers(n)
    counts = {}
    for i in range(width):
        for layer in layers[(first + i) % modulus::modulus]:
            counts.update(layer)
    rank = lambda t: t[1] + 2 * t[2] + 3 * t[3]
    scale, factor = data["scale"], data["factor"]
    if not 0 < factor <= scale:
        raise ValueError("invalid mass scale")
    coverage = dict.fromkeys(counts, 0)
    for key, coefficient in data["records"]:
        if coefficient <= 0 or key < 0:
            raise ValueError("invalid clique mass")
        path = decode(key, n, k, width)
        if (rank(path[0]) - first) % modulus:
            raise ValueError("wrong starting phase")
        weight = coefficient * factor * min(counts[t] for t in path)
        for t in path:
            coverage[t] += weight

    lower = center % modulus
    upper = (3 * n - center) % modulus
    left, right = {}, {}
    for t, size in counts.items():
        phase = rank(t) % modulus
        diff = scale * size - coverage[t]
        if phase in {lower, upper}:
            if diff < 0:
                raise ValueError("rounded cover exceeds the central budget")
            (left if phase == lower else right)[t] = diff
        elif diff >= 0:
            raise ValueError("noncentral type needs strict overcoverage")

    if lower != upper:
        # Complete the rounded marginals with two-vertex cliques. Reserve a
        # positive unit on every possible type edge first, so all labelled
        # one-step and batch edges occur in the final distribution.
        edges = []
        for t in left:
            for digit in range(4):
                amount = k if digit == 3 else 1
                if t[digit] < amount:
                    continue
                u = list(t)
                u[digit] -= amount
                u[(digit + 1) % 4] += amount
                u = tuple(u)
                edges.append((t, u))
                left[t] -= 1
                right[u] -= 1
        if min(left.values()) < 0 or min(right.values()) < 0:
            raise ValueError("positive reserves exceed the available masses")
        total = sum(left.values())
        if total != sum(right.values()):
            raise ValueError("unequal central budgets")
        li = {t: i + 2 for i, t in enumerate(left)}
        ri = {u: i + 2 + len(left) for i, u in enumerate(right)}
        graph = Flow(2 + len(left) + len(right))
        for t, v in left.items():
            graph.add(0, li[t], v)
        for u, v in right.items():
            graph.add(ri[u], 1, v)
        for t, u in edges:
            graph.add(li[t], ri[u], total + 1)
        if graph.maximum(0, 1, total) != total:
            raise ValueError("unable to cover the two central residues exactly")
    # For one central residue, its residual masses are singleton cliques.
    peak = sum(counts[t] for t in left)
    print(f"n={n}, k={k}, verified {width} residues, sharp size {peak}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?",
                        default=Path(__file__).with_name("d3-window-81.json.gz"))
    verify(parser.parse_args().certificate)
