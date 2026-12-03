"""Verify the four-letter central-residue theorem at k=4 by exact arithmetic.

Run from any directory with Python 3 and python-flint. The latter is used only
by the existing verifier for small exceptional fibre covers.
"""
from collections import Counter, defaultdict, deque
from gzip import open as open_gzip
from math import lcm, prod
from pathlib import Path
import json

from d3_first_diagonal import full_support, rank_sizes, verify as verify_fibres
from d3_phase_blocks import mass, phase_sizes, rank, traces, types


def require(condition, message):
    if not condition:
        raise ValueError(message)


def local_diamonds(paths, selected):
    """Find paths differing at one vertex, preferring paths with extra weight."""
    groups = defaultdict(list)
    for index, path in enumerate(paths):
        for j in range(1, len(path) - 1):
            groups[j, path[:j] + path[j + 1:]].append((path[j], index))
    moves = {}
    for alternatives in groups.values():
        for a, first in alternatives:
            for b, second in alternatives:
                support = int(first in selected) + int(second in selected)
                if a != b and ((a, b) not in moves or moves[a, b][0] < support):
                    moves[a, b] = support, first, second
    return moves


def verify_block(n, seed):
    words, outside, active = list(types(n)), list(types(n - 4)), list(types(4))
    word_id = {t: i for i, t in enumerate(words)}
    active_id = {t: i for i, t in enumerate(active)}
    paths = [tuple(active_id[t] for t in p) for p in traces(4)]
    visits = Counter(u for p in paths for u in p)
    selected = seed['select']
    slot = {p: j for j, p in enumerate(selected)}
    require(len(slot) == len(selected) and all(0 <= p < len(paths) for p in slot), 'invalid paths')
    factors = seed['values']
    if seed.get('reflected'):
        mirror = dict(zip((t for t in words if t <= t[::-1]), factors, strict=True))
        factors = [mirror[min(t, t[::-1])] for t in words]
    require(len(factors) == len(words) and min(factors) >= 0, 'invalid factors')
    sizes = phase_sizes(n, 13)
    common = lcm(*sizes)
    scale = 1 << (13 * seed['bits'])
    reserve = scale >> seed['reserve']
    require(reserve > 0, 'empty full-path reserve')
    total = common * scale * min(sizes)
    target = [mass(t) * (total // sizes[rank(t) % 13]) for t in words]

    # Every path gets the same positive reserve for a given outside type.
    # The selected paths also receive a product of vertex factors.
    origins, multipliers, extras, anchors = [], [], [], {}
    for zi, z in enumerate(outside):
        ids = [word_id[tuple(a + b for a, b in zip(z, u))] for u in active]
        origins.append(ids)
        multiplier = mass(z) * common
        multipliers.append(multiplier)
        extra = [prod(factors[ids[u]] for u in paths[p]) for p in selected]
        extras.append(extra)
        j = max(range(len(extra)), key=extra.__getitem__)
        weight = multiplier * (reserve + extra[j])
        start = rank(z)
        if start not in anchors or weight > anchors[start][0]:
            anchors[start] = weight, zi, selected[j]

    def baseline():
        received = [0] * len(words)
        cost = 0
        for ids, multiplier, extra in zip(origins, multipliers, extras):
            row = [reserve * visits[u] for u in range(len(active))]
            for p, weight in zip(selected, extra):
                for u in paths[p]:
                    row[u] += weight
            for i, subtotal in zip(ids, row):
                received[i] += multiplier * subtotal
            cost += multiplier * (len(paths) * reserve + sum(extra))
        return received, cost

    initial, _ = baseline()
    residual = [a - b for a, b in zip(target, initial)]
    by_rank = defaultdict(list)
    rank_error = [0] * (3 * n + 1)
    for i, t in enumerate(words):
        by_rank[rank(t)].append(i)
        rank_error[rank(t)] += residual[i]
    corrections = defaultdict(int)
    for s in range(3 * (n - 4) + 1):
        _, zi, p = anchors[s]
        change = rank_error[s]
        corrections[zi, p] += change
        for j, u in enumerate(paths[p], s):
            rank_error[j] -= change
            residual[origins[zi][u]] -= change
    require(not any(rank_error), 'unbalanced rank totals')

    # Move the remaining errors along a tree within each rank. A diamond
    # transfers mass between two types and preserves the other twelve ranks.
    moves = local_diamonds(paths, slot)
    neighbors = [{} for _ in words]
    for zi, ids in enumerate(origins):
        for (a, b), (_, p, q) in moves.items():
            i, j = ids[a], ids[b]
            if i >= j:
                continue
            extra = min(extras[zi][slot[t]] if t in slot else 0 for t in (p, q))
            available = multipliers[zi] * (reserve + extra)
            if j not in neighbors[i] or neighbors[i][j][0] < available:
                neighbors[i][j] = available, zi, p, q
                neighbors[j][i] = available, zi, q, p
    for layer in by_rank.values():
        root = max(layer, key=target.__getitem__)
        seen, queue, tree = {root}, deque([root]), []
        while queue:
            i = queue.popleft()
            for j, (_, zi, p, q) in neighbors[i].items():
                if j not in seen:
                    seen.add(j)
                    queue.append(j)
                    tree.append((i, j, zi, p, q))
        require(len(seen) == len(layer), 'disconnected layer')
        for i, j, zi, p, q in reversed(tree):
            change = residual[j]
            corrections[zi, p] -= change
            corrections[zi, q] += change
            residual[i] += change
            residual[j] = 0
    require(not any(residual), 'unbalanced types')

    # Recompute the incidence equations from the final path masses. All
    # unmodified paths are positive because their common reserve is positive.
    received, cost = baseline()
    for (zi, p), change in corrections.items():
        extra = extras[zi][slot[p]] if p in slot else 0
        require(multipliers[zi] * (reserve + extra) + change > 0, 'nonpositive path')
        for u in paths[p]:
            received[origins[zi][u]] += change
        cost += change
    require(received == target and cost == total, 'incorrect final path marginals')
    return sizes


def main():
    filename = Path(__file__).with_name('d3-four-blocks.json.gz')
    with open_gzip(filename, 'rt', encoding='utf-8') as stream:
        data = json.load(stream)
    normal = set(range(5))
    for n in range(1, 5):
        full_support(n, rank_sizes(n))
    for dim, seed in data['blocks'].items():
        n = int(dim)
        sizes = verify_block(n, seed)
        normal.add(n)
        print(f'Dimension {n}: verified positive path masses on all types', flush=True)
        if n == 68:
            require(7350 * min(sizes) >= 7349 * max(sizes), 'invalid contraction')
    require(68 in normal and 4**9 * 204 < 7350**2, 'missing large-dimension bound')
    direct = {int(n) for n in data['fibres']}
    for n in sorted(direct):
        verify_fibres(4, data['fibres'][str(n)], n)
    for n in range(4, 141):
        if n in direct or n <= 10:
            continue
        splits = [(a, n-a) for a in normal if n-a in normal and n-a >= max(4, a)]
        require(bool(splits), f'missing dimension {n}')
        a, b = min(splits)
        left, right = phase_sizes(a, 13), phase_sizes(b, 13)
        central = phase_sizes(n, 13)[(3*n//2) % 13]
        require(sum(x*y for x, y in zip(sorted(left), sorted(right))) == central,
                f'incorrect phase alignment at {n}')
    print('All finite dimensions through 140 and the two-block contraction passed.')


if __name__ == '__main__':
    main()
