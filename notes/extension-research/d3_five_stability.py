"""Exact local LYM gaps and contraction constants for separation five."""

from collections import deque
from fractions import Fraction
from itertools import product
from math import lcm

from d3_phase_blocks import phase_sizes


def min_cut(node_count, arcs, source, sink):
    """Return an integer minimum cut capacity using augmenting level graphs."""
    adj = [[] for _ in range(node_count)]
    dest, cap = [], []
    for u, v, value in arcs:
        adj[u].append(len(cap))
        adj[v].append(len(cap) + 1)
        dest.extend((v, u))
        cap.extend((value, 0))

    total = 0
    while True:
        level = [-1] * node_count
        level[source] = 0
        todo = deque([source])
        while todo:
            u = todo.popleft()
            for edge in adj[u]:
                v = dest[edge]
                if cap[edge] and level[v] < 0:
                    level[v] = level[u] + 1
                    todo.append(v)
        if level[sink] < 0:
            return total
        pointers = [0] * node_count

        def push(u, limit):
            if u == sink:
                return limit
            while pointers[u] < len(adj[u]):
                edge = adj[u][pointers[u]]
                v = dest[edge]
                if cap[edge] and level[v] == level[u] + 1:
                    sent = push(v, min(limit, cap[edge]))
                    if sent:
                        cap[edge] -= sent
                        cap[edge ^ 1] += sent
                        return sent
                pointers[u] += 1
            return 0

        while sent := push(source, sum(cap[e] for e in adj[source])):
            total += sent


def gap(lower, upper):
    words = lower + upper
    ids = {word: i for i, word in enumerate(words)}
    anchor, count = words[0], len(words)
    source, sink = count, count + 1
    unit = lcm(len(lower), len(upper))
    large = 2 * unit + 1
    arcs = [(source, ids[x], unit // len(lower)) for x in lower]
    arcs.extend((ids[y], sink, unit // len(upper)) for y in upper)
    for x in lower:
        for j, digit in enumerate(x):
            if digit < 3:
                y = x[:j] + (digit + 1,) + x[j + 1:]
                arcs.append((ids[x], ids[y], large))

    best = unit
    for word in words[1:]:
        # A permutation among equal digits of the anchor fixes that anchor.
        # The lexicographically first word of each resulting orbit suffices.
        if any(anchor[i] == anchor[j] and word[i] > word[j]
               for j in range(len(word)) for i in range(j)):
            continue
        for left, right in ((anchor, word), (word, anchor)):
            pins = [(source, ids[left], large), (ids[right], sink, large)]
            cost = min_cut(count + 2, arcs + pins, source, sink)
            best = min(best, cost - unit)
    return Fraction(best, unit)


def main():
    layers = [[] for _ in range(16)]
    for word in product(range(4), repeat=5):
        layers[sum(word)].append(word)
    gaps = [gap(layers[j], layers[j + 1]) for j in range(8)]
    expected = [Fraction(1, v) for v in (5, 15, 35, 65, 101, 135, 155, 155)]
    if gaps != expected or max(map(len, layers)) != 155:
        raise ValueError(f"unexpected layer gaps {gaps}")

    q99, q30, q5 = Fraction(1, 4400), Fraction(19, 100), Fraction(154, 155)
    for b, bound in ((99, q99), (30, q30), (5, q5)):
        phases = phase_sizes(b, 16)
        if Fraction(max(phases) - min(phases), max(phases)) > bound:
            raise ValueError(f"block {b} fails its phase recurrence bound")
    ratios = []
    for t in range(99):
        n = 6 + 2 * 99 + t
        err = q99**2 * q30**(t // 30) * q5**((t % 30) // 5)
        ratios.append((155 * 186 * (3 * (n - 5) + 4) * err, t))
    worst = (Fraction(11542980372, 11637109375), 29)
    if max(ratios) != worst or worst[0] >= 1:
        raise ValueError("invalid contraction constant")
    print("LYM gap 1/155; local missed weight at least 1/186.")
    print(f"Tail from n=204 conditional on normalized blocks 30 and 99; "
          f"largest initial ratio {worst[0]} at remainder {worst[1]}.")


if __name__ == "__main__":
    main()
