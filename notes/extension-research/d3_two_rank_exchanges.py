"""Check simultaneous changes on two outsider ranks at n = 2k+1.

For the lower central residue A, take two outsider ranks separated by at
least 3k+1. Their union S is separated. Strict Hall expansion from S into
A implies that every nonempty labelled subset of additions forces more
deletions than additions. All capacities are Python integers.

Run "python3 d3_two_rank_exchanges.py 2 15" for every k from 2 through 15.
"""

import argparse
from functools import lru_cache
from itertools import combinations

from d3_phase_exchange import Flow, neighbour_types, rank_layers


def first_nonexpanding_pair(k):
    n = 2 * k + 1
    modulus = 3 * k + 1
    layers = rank_layers(n)
    central = (0, modulus, 2 * modulus)
    right = [(t, mass) for r in central for t, mass in layers[r].items()]
    right_index = {t: j for j, (t, _) in enumerate(right, 2)}

    @lru_cache(None)
    def rows(rank):
        result = []
        for counts, mass in layers[rank].items():
            neighbours = []
            for target in central:
                if abs(target - rank) <= 3 * k:
                    neighbours.extend(
                        right_index[t]
                        for t in neighbour_types(counts, target - rank, k, layers[target])
                    )
            result.append((mass, neighbours))
        return result

    checked = 0
    outsiders = [r for r in range(3 * n + 1) if r not in central]
    for low, high in combinations(outsiders, 2):
        if high - low < modulus:
            continue
        left = rows(low) + rows(high)
        total = sum(mass for mass, _ in left)
        # Each left vertex demands 1 + 1/scale units and each right vertex
        # supplies one. Since 0 < |U|/scale < 1 for nonempty U ⊆ S, feasibility
        # is equivalent to |N(U)| >= |U|+1 for every such U. Scale to integers.
        scale = total + 1
        demand = (scale + 1) * total
        first_left = 2 + len(right)
        graph = Flow(first_left + len(left))
        for j, (_, mass) in enumerate(right, 2):
            graph.add(j, 1, scale * mass)
        for j, (mass, neighbours) in enumerate(left, first_left):
            graph.add(0, j, (scale + 1) * mass)
            for target in neighbours:
                graph.add(j, target, demand)
        # Every pair of adjacent types induces a biregular labelled graph.
        # Spreading its flow equally over labelled edges gives the same
        # per-vertex demand and capacity as the type calculation.
        if graph.maximum(0, 1, demand) < demand:
            return checked, (low, high)
        checked += 1
    return checked, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int, nargs="?")
    args = parser.parse_args()
    last = args.first if args.last is None else args.last
    if not 2 <= args.first <= last:
        parser.error("expected 2 <= first <= last")
    for k in range(args.first, last + 1):
        checked, failure = first_nonexpanding_pair(k)
        if failure is not None:
            print(f"n={2*k+1}, k={k}: strict Hall fails on ranks {failure}", flush=True)
            return 1
        print(f"n={2*k+1}, k={k}: strict Hall for all {checked} rank pairs", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
