"""Check exact phase-uniform full-path covers in the four-letter cube.

Only Python's standard library is required. The integer seeds approximate path
masses. Two exact integer corrections below make the prescribed marginals hold.
The last pass independently recomputes every marginal and tests all weights.
"""
import json
from collections import defaultdict, deque
from math import lcm, prod
from pathlib import Path

from d3_first_diagonal import full_support, multiplicity as mass, rank, rank_sizes, types, verify as verify_fibres


def traces(k):
    """Each step chooses the old digit of one of the active coordinates."""
    def extend(path):
        t = path[-1]
        if t[3] == k:
            yield tuple(path)
        for j in range(3):
            if t[j]:
                v = list(t)
                v[j] -= 1
                v[j+1] += 1
                yield from extend(path + [tuple(v)])
    return list(extend([(k, 0, 0, 0)]))


def phase_sizes(n, modulus):
    sizes = [1] + [0] * (modulus - 1)
    for _ in range(n):
        sizes = [sum(sizes[(i-j) % modulus] for j in range(4)) for i in range(modulus)]
    return sizes


def verify(n, k, seed):
    words, outside, active = list(types(n)), list(types(n-k)), list(types(k))
    paths = traces(k)
    ids = {t: i for i, t in enumerate(words)}
    local = {u: i for i, u in enumerate(active)}
    paths = [tuple(local[u] for u in path) for path in paths]
    total_types = [[ids[tuple(a+b for a, b in zip(z, u))] for u in active] for z in outside]
    period, count = 3*k+1, len(paths)
    sizes = phase_sizes(n, period)
    common = lcm(*sizes)
    exponent, factors = seed['bits'], seed['values']
    direct = seed['form'] == 'path'
    if seed['form'] not in ('path', 'vertex') or len(factors) != (
            len(outside)*count if direct else len(words)):
        raise ValueError('invalid seed')
    unit = 1 << (exponent if direct else period*exponent)
    total = unit * min(sizes) * common
    target = [mass(t) * (total // sizes[rank(t) % period]) for t in words]
    weights = []
    residual = target.copy()
    anchors = {}
    for zi, (z, ids_z) in enumerate(zip(outside, total_types)):
        orbit = mass(z) * common
        start = rank(z)
        for pi, path in enumerate(paths):
            j = len(weights)
            value = orbit * (factors[j] if direct else prod(factors[ids_z[u]] for u in path))
            weights.append(value)
            if start not in anchors or value > weights[anchors[start]]:
                anchors[start] = j
            for u in path:
                residual[ids_z[u]] -= value

    # A full path takes exactly one unit from each of M consecutive ranks.
    # Matching rank totals first leaves only discrepancies within each rank.
    rank_error = [0] * (3*n+1)
    for t, value in zip(words, residual):
        rank_error[rank(t)] += value
    for start in range(3*(n-k)+1):
        j = anchors[start]
        correction = rank_error[start]
        weights[j] += correction
        zi, pi = divmod(j, count)
        for s, u in enumerate(paths[pi], start):
            rank_error[s] -= correction
            residual[total_types[zi][u]] -= correction
    if any(rank_error):
        raise ValueError('rank totals are inconsistent')

    # Pairs of traces that differ at exactly one rank can move mass between
    # two types without affecting any other type. Pick a spanning tree on
    # each rank and transfer the residual from its leaves towards its root.
    alternatives = {}
    for i, path in enumerate(paths):
        for j, other in enumerate(paths[:i]):
            pairs = [(u, v) for u, v in zip(path, other) if u != v]
            if len(pairs) == 1:
                u, v = pairs[0]
                alternatives.setdefault((u, v), (i, j))
    adjacency = [[] for _ in words]
    for zi, ids_z in enumerate(total_types):
        offset = zi*count
        for (u, v), (i, j) in alternatives.items():
            a, b = ids_z[u], ids_z[v]
            adjacency[a].append((b, offset+i, offset+j))
            adjacency[b].append((a, offset+j, offset+i))
    layers = defaultdict(list)
    for i, t in enumerate(words):
        layers[rank(t)].append(i)
    for layer in layers.values():
        root = max(layer, key=target.__getitem__)
        seen, todo, tree = {root}, deque([root]), []
        while todo:
            parent = todo.popleft()
            for child, take_parent, take_child in adjacency[parent]:
                if child not in seen:
                    seen.add(child)
                    todo.append(child)
                    tree.append((parent, child, take_parent, take_child))
        if len(seen) != len(layer):
            raise ValueError('disconnected rank')
        for parent, child, left, right in reversed(tree):
            value = residual[child]
            weights[left] -= value
            weights[right] += value
            residual[parent] += value
            residual[child] = 0
    if any(residual) or min(weights) <= 0:
        raise ValueError(f'nonpositive or unbalanced path mass at n={n}, k={k}')

    # Direct certificate check. It is independent of how repairs were made.
    received = [0] * len(words)
    for zi, ids_z in enumerate(total_types):
        for pi, path in enumerate(paths):
            for u in path:
                received[ids_z[u]] += weights[zi*count+pi]
    if received != target or sum(weights) != total:
        raise ValueError('incorrect certificate')
    return sizes


def main():
    data = json.loads(Path(__file__).with_name('d3-phase-blocks.json').read_text())
    normal = set(range(4))
    for n in range(1, 4):
        full_support(n, rank_sizes(n))
    for dim, seed in data.items():
        n, k = map(int, dim.split(','))
        if k != 3:
            raise ValueError('unexpected separation')
        if seed['form'] == 'fibre':
            if n != 7:
                raise ValueError('unexpected exceptional dimension')
            verify_fibres(k, seed, n)
            continue
        sizes = verify(n, k, seed)
        normal.add(n)
        print(f'n={n}, k={k}: positive full paths, {len(sizes)} uniform phase marginals', flush=True)

    if '7,3' not in data or 33 not in normal:
        raise ValueError('missing certificate')
    for n in range(3, 70):
        if n == 7:
            continue
        pairs = [(a, n-a) for a in normal if n-a in normal and n-a >= max(3, a)]
        if not pairs:
            raise ValueError(f'no split for dimension {n}')
        a, b = min(pairs)
        A, B = phase_sizes(a, 10), phase_sizes(b, 10)
        r = 3*n//2 % 10
        aligned = sum(A[i] * B[(r-i) % 10] for i in range(10))
        if aligned != sum(x*y for x, y in zip(sorted(A), sorted(B))) or aligned != phase_sizes(n, 10)[r]:
            raise ValueError(f'central phases fail the rearrangement check at {n}')
    sizes = phase_sizes(33, 10)
    if 1500 * min(sizes) < 1499 * max(sizes):
        raise ValueError('dimension 33 fails its contraction bound')
    print('Verified every split through 69 and the contraction bound for all dimensions from 70.')


if __name__ == '__main__':
    main()
