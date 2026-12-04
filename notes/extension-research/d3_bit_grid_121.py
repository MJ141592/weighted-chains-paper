"""Replay a box-path certificate for families determined by the two bit counts."""

from collections import deque
from math import comb, lcm
from pathlib import Path
import gzip
import json
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def local_path_law(k):
    """Return the integer rank weights after checking all one-step couplings."""
    rows = []
    for rank in range(3 * k + 1):
        row = [comb(k, i) * comb(k, rank - 2 * i) if 0 <= rank - 2 * i <= k else 0
               for i in range(k + 1)]
        rows.append(row)
    widths = list(map(sum, rows))
    for rank in range(3 * k):
        current, following = rows[rank:rank + 2]
        cross = 0
        for i in range(k + 1):
            supply = current[i] * widths[rank + 1]
            demand = following[i] * widths[rank]
            cross += supply - demand
            require(0 <= cross <= supply, 'invalid one-step distribution')
            require(not cross or (i < k and following[i + 1]), 'missing diagonal step')
            require(supply == cross or following[i], 'missing vertical step')
        require(cross == 0, 'unequal local marginal masses')
    return widths


def saturates(edges, left, right):
    """Check the residual transportation problem by an integer Dinic max flow."""
    vertices = list(left) + list(right)
    index = {p: i for i, p in enumerate(vertices)}
    source = len(vertices)
    sink = source + 1
    graph = [[] for _ in range(sink + 1)]

    def add(a, b, capacity):
        graph[a].append([b, len(graph[b]), capacity])
        graph[b].append([a, len(graph[a]) - 1, 0])

    target = sum(left.values())
    if target != sum(right.values()):
        return False
    for p, amount in left.items():
        add(source, index[p], amount)
    for p, amount in right.items():
        add(index[p], sink, amount)
    for p, q in edges:
        add(index[p], index[q], target)

    value = 0
    while value < target:
        level = [-1] * len(graph)
        level[source] = 0
        queue = deque([source])
        while queue:
            v = queue.popleft()
            for w, _, capacity in graph[v]:
                if capacity > 0 and level[w] < 0:
                    level[w] = level[v] + 1
                    queue.append(w)
        if level[sink] < 0:
            return False
        current = [0] * len(graph)

        def augment(v, limit):
            if v == sink:
                return limit
            while current[v] < len(graph[v]):
                edge = graph[v][current[v]]
                w, reverse, capacity = edge
                if capacity > 0 and level[w] == level[v] + 1:
                    sent = augment(w, min(limit, capacity))
                    if sent:
                        edge[2] -= sent
                        graph[w][reverse][2] += sent
                        return sent
                current[v] += 1
            return 0

        while value < target:
            sent = augment(source, target - value)
            if not sent:
                break
            value += sent
    return True


def verify(path):
    with gzip.open(path, 'rt', encoding='utf-8') as stream:
        data = json.load(stream)
    n, k, denominator = (data[name] for name in ('n', 'k', 'denominator'))
    require(all(type(a) is int for a in (n, k, denominator)), 'invalid integer parameters')
    require(n % 2 == 1 and 1 <= k <= n and denominator > 0, 'invalid parameters')
    grid = n + 1
    exterior = n - k + 1
    modulus = 3 * k + 1
    lower = (3 * n // 2) % modulus
    upper = ((3 * n + 1) // 2) % modulus
    numerators = data['numerators']
    require(len(numerators) == (exterior**2 + 1) // 2, 'wrong multiplier count')
    require(all(type(p) is int and p >= 0 for p in numerators), 'invalid clique multiplier')

    widths = local_path_law(k)
    common = lcm(*widths)
    scale = 2 * denominator * common
    local_prices = [[comb(k, i) * comb(k, j) * (common // widths[2 * i + j])
                     for j in range(k + 1)] for i in range(k + 1)]
    choose = [comb(n - k, i) for i in range(exterior)]
    cover = [0] * grid**2
    for a in range(exterior):
        for b in range(exterior):
            z = a * exterior + b
            coefficient = numerators[min(z, exterior**2 - 1 - z)] * choose[a] * choose[b]
            local_lower = (lower - 2 * a - b) % modulus
            local_upper = (upper - 2 * a - b) % modulus
            coefficient *= widths[local_lower] + widths[local_upper]
            for i, row in enumerate(local_prices):
                position = (a + i) * grid + b
                for j, price in enumerate(row):
                    cover[position + j] += coefficient * price

    left, right = {}, {}
    optimum = 0
    for p, price in enumerate(cover):
        h, u = divmod(p, grid)
        weight = comb(n, h) * comb(n, u)
        colour = (2 * h + u) % modulus
        if colour == lower or colour == upper:
            remainder = scale * weight - price
            require(remainder > 0, f'central cell {(h, u)} is overpriced')
            if colour == lower:
                left[p] = remainder
                optimum += weight
            else:
                right[p] = remainder
        else:
            require(price > scale * weight, f'exterior cell {(h, u)} has no strict excess')

    # Reserve one unit on each edge. Connectivity makes the two colour classes
    # the only ways to select exactly one endpoint of each positive edge.
    incident = {v: set() for v in (*left, *right)}
    edges = []
    for p in left:
        h, u = divmod(p, grid)
        for a, b in ((0, 1), (1, -1), (-k, -k)):
            i, j = h + a, u + b
            if 0 <= i < grid and 0 <= j < grid:
                q = i * grid + j
                require(q in right, 'wrong colour at central edge')
                edges.append((p, q))
                incident[p].add(q)
                incident[q].add(p)
                left[p] -= 1
                right[q] -= 1
    require(all(amount >= 0 for amount in (*left.values(), *right.values())), 'missing edge reserve')
    first = next(iter(left))
    seen = {first}
    queue = deque(seen)
    while queue:
        p = queue.popleft()
        new = incident[p] - seen
        seen.update(new)
        queue.extend(new)
    require(len(seen) == len(incident), 'disconnected central edge graph')
    require(saturates(edges, left, right), 'the central residual transportation problem is infeasible')
    print(f'Verified {grid**2} vertices, {len(numerators)} multipliers and {len(edges)} central edges. '
          f'Maximum {optimum}, attained only by residues {lower} and {upper} modulo {modulus}.')
    return optimum


if __name__ == '__main__':
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('d3-bit-grid-121.json.gz'))
