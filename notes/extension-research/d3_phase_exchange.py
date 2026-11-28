"""Exact maximum gain from mixing a central residue with one other residue.

Run `python3 d3_phase_exchange.py 5 29` for every open-range k and offset
in these dimensions, or `python3 d3_phase_exchange.py 160 --k 79 --offset 1`.
All capacities are Python integers. Zero gain allows ties.

The vertices on each side are grouped by digit counts. An allowed type edge
is a nonempty biregular bipartite graph on the corresponding labelled words,
by coordinate symmetry. A type flow lifts by distributing its mass equally
over these edges. Conversely, summing a labelled flow over each pair of
types gives a type flow of the same value. The bipartite matching theorem
then identifies the unmatched mass with the largest improvement over the
central family among *all* labelled subsets of the two residues.
"""

import argparse
from collections import deque
from math import comb
import sys


class Flow:
    def __init__(self, size):
        self.neighbours = [[] for _ in range(size)]
        self.capacity = [{} for _ in range(size)]

    def add(self, start, end, capacity):
        self.neighbours[start].append(end)
        self.neighbours[end].append(start)
        self.capacity[start][end] = capacity
        self.capacity[end][start] = 0

    def maximum(self, source, sink, limit):
        sys.setrecursionlimit(max(sys.getrecursionlimit(), len(self.neighbours) + 100))
        value = 0
        while value < limit:
            level = [-1] * len(self.neighbours)
            level[source] = 0
            queue = deque([source])
            while queue:
                node = queue.popleft()
                for target in self.neighbours[node]:
                    if level[target] < 0 and self.capacity[node][target]:
                        level[target] = level[node] + 1
                        queue.append(target)
            if level[sink] < 0:
                break
            next_edge = [0] * len(level)

            def send(node, available):
                if node == sink:
                    return available
                while next_edge[node] < len(self.neighbours[node]):
                    target = self.neighbours[node][next_edge[node]]
                    residual = self.capacity[node][target]
                    if residual and level[target] == level[node] + 1:
                        sent = send(target, min(available, residual))
                        if sent:
                            self.capacity[node][target] -= sent
                            self.capacity[target][node] += sent
                            return sent
                    next_edge[node] += 1
                return 0

            while value < limit:
                sent = send(source, limit - value)
                if not sent:
                    break
                value += sent
        return value


def rank_layers(n):
    layers = [{} for _ in range(3 * n + 1)]
    for zeros in range(n + 1):
        for ones in range(n - zeros + 1):
            rest = n - zeros - ones
            prefix = comb(n, zeros) * comb(n - zeros, ones)
            for twos in range(rest + 1):
                threes = rest - twos
                counts = (zeros, ones, twos, threes)
                layers[ones + 2 * twos + 3 * threes][counts] = prefix * comb(rest, twos)
    return layers


def below_within_k(low, high, k):
    # Match the common digits, then pair the remaining digits in sorted order.
    return (low[0] >= high[0] and low[0] + low[1] >= high[0] + high[1]
            and low[3] <= high[3] and sum(abs(a - b) for a, b in zip(low, high)) <= 2 * k)


def neighbour_types(counts, change, k, target_layer):
    step = 1 if change > 0 else -1
    if abs(change) in (1, 3 * k):
        # Only unit moves, or k simultaneous extreme-digit moves, are possible.
        distance = abs(change)
        if distance == 1:
            pairs = [(j, j + step, 1) for j in range(4) if 0 <= j + step <= 3]
        else:
            pairs = [(0, 3, k)] if step == 1 else [(3, 0, k)]
        for old, new, amount in pairs:
            if counts[old] >= amount:
                changed = list(counts)
                changed[old] -= amount
                changed[new] += amount
                yield tuple(changed)
    else:
        for candidate in target_layer:
            low, high = (counts, candidate) if step == 1 else (candidate, counts)
            if below_within_k(low, high, k):
                yield candidate


def maximum_gain(n, k, offset, layers):
    modulus = 3 * k + 1
    residue = (3 * n // 2) % modulus
    adding = range((residue + offset) % modulus, 3 * n + 1, modulus)
    original = range(residue, 3 * n + 1, modulus)
    outsiders = [(s, t, mass) for s in adding for t, mass in layers[s].items()]
    original_ids = {t: i for i, t in enumerate(t for r in original for t in layers[r])}
    total = sum(mass for _, _, mass in outsiders)
    first_original = 2 + len(outsiders)
    network = Flow(first_original + len(original_ids))
    for r in original:
        for t, mass in layers[r].items():
            network.add(first_original + original_ids[t], 1, mass)
    for i, (s, t, mass) in enumerate(outsiders, 2):
        network.add(0, i, mass)
        for change in (-offset, modulus - offset):
            target = s + change
            if 0 <= target <= 3 * n:
                for u in neighbour_types(t, change, k, layers[target]):
                    network.add(i, first_original + original_ids[u], total)
    return total - network.maximum(0, 1, total)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("first", type=int)
    parser.add_argument("last", nargs="?", type=int)
    parser.add_argument("--k", type=int, help="default: every 2 <= k < n/2")
    parser.add_argument("--offset", type=int, help="default: all other residues")
    args = parser.parse_args()
    last = args.first if args.last is None else args.last
    if args.first < 1 or last < args.first:
        parser.error("expected 1 <= first <= last")
    for n in range(args.first, last + 1):
        layers = rank_layers(n)
        checked = 0
        for k in ([args.k] if args.k is not None else range(2, (n + 1) // 2)):
            if not 2 <= k <= n:
                parser.error("k must lie between 2 and n")
            modulus = 3 * k + 1
            offsets = [args.offset] if args.offset is not None else range(1, modulus)
            for offset in offsets:
                if not 1 <= offset < modulus:
                    parser.error("offset must lie between 1 and 3k")
                gain = maximum_gain(n, k, offset, layers)
                if gain:
                    print(f"n={n}, k={k}, offset={offset}, maximum gain={gain}", flush=True)
                    return 1
                checked += 1
        print(f"n={n}: zero gain in {checked} residue comparisons", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
