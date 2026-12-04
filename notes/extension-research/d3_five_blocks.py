"""Verify the unrestricted four-letter conjecture at separation five.

The packaged dyadic seeds specify positive approximate path weights. Integer
rank corrections and single-vertex path exchanges construct the exact covers.
Run without arguments for all new blocks and finite dimension splits, or use
--block N to replay one normalized block.
"""
import argparse
import base64
from collections import Counter, defaultdict, deque
import gzip
import json
from math import lcm, prod
from pathlib import Path
from struct import iter_unpack

from d3_phase_blocks import mass, phase_sizes, rank, traces, types
from d3_separation_four import local_diamonds, require

K = 5
PERIOD = 16
BITS = 84
UNIT = 1 << BITS
DATA = Path(__file__).with_name('d3-five-blocks.json.gz')


def factors(n, seed):
    """Recover each exact dyadic numerator, reflecting the half type table."""
    packed = base64.b64decode(seed['factors'], validate=True)
    numbers = ((v & ((1 << 53) - 1)) << (v >> 53)
               for v, in iter_unpack('<Q', packed))
    reps = (t for t in types(n) if t <= t[::-1])
    half = dict(zip(reps, numbers, strict=True))
    require(min(half.values()) > 0, 'nonpositive factor')
    return {t: half[min(t, t[::-1])] for t in types(n)}


def shifted(z, active):
    return [tuple(a+b for a, b in zip(z, u)) for u in active]


def scaled_path_products(z, active, paths, vertex, exponent, amounts):
    local = [vertex[t] for t in shifted(z, active)]
    return [(a * prod(local[i] for i in p)) >> exponent for a, p in zip(amounts, paths, strict=True)]


def path_extras(n, data, active, paths):
    """Lift a smaller face by adding one uniformly placed inactive digit."""
    seed = data['lift'].get(str(n), data['normal'].get(str(n)))
    base = seed.get('seed', n)
    start = data['normal'][str(base)]
    choose = start['select']
    require(seed['select'] == choose and len(set(choose)) == len(choose)
            and all(0 <= j < len(paths) for j in choose), 'incorrect path indices')
    selected = [paths[j] for j in choose]
    vertex = factors(base, start)
    amounts = [UNIT] * len(selected)
    table = {z: scaled_path_products(z, active, selected, vertex, PERIOD*start['bits'], amounts)
             for z in types(base-K)}
    for b in range(base+1, n+1):
        following = {}
        for z in types(b-K):
            row = [0] * len(selected)
            for j, count in enumerate(z):
                if count:
                    prev = list(z)
                    prev[j] -= 1
                    for t, amount in enumerate(table[tuple(prev)]):
                        row[t] += count * amount
            following[z] = [v // (b-K) for v in row]
        table = following
    if n > base:
        vertex = factors(n, seed)
        for z in table:
            table[z] = scaled_path_products(z, active, selected, vertex, PERIOD*seed['bits'], table[z])
    return choose, 1 << (BITS-seed['reserve']), table


def verify(n, data):
    universe, local = list(types(n)), list(types(K))
    word_id = {v: i for i, v in enumerate(universe)}
    local_id = {v: i for i, v in enumerate(local)}
    paths = [tuple(local_id[u] for u in p) for p in traces(K)]
    select, reserve, table = path_extras(n, data, local, paths)
    slots = {p: i for i, p in enumerate(select)}
    visits = Counter(u for p in paths for u in p)
    phases = phase_sizes(n, PERIOD)
    common = lcm(*phases)
    cost = UNIT * common * min(phases)
    target = [mass(t) * (cost // phases[rank(t) % PERIOD]) for t in universe]
    received = [0] * len(target)
    faces = []
    anchors = {}
    paid = 0
    for z in types(n-K):
        ids = [word_id[t] for t in shifted(z, local)]
        multiplier = mass(z) * common
        extras = table.pop(z)
        face = len(faces)
        faces.append((ids, multiplier, extras))
        row = [visits[i]*reserve for i in range(len(local))]
        for p, amount in zip(select, extras):
            for u in paths[p]:
                row[u] += amount
        for i, amount in zip(ids, row):
            received[i] += multiplier * amount
        paid += multiplier * (len(paths)*reserve + sum(extras))
        best = max(range(len(extras)), key=extras.__getitem__)
        price = multiplier * (reserve + extras[best])
        s = rank(z)
        if s not in anchors or price > anchors[s][0]:
            anchors[s] = (price, face, select[best])

    residual = [a-b for a,b in zip(target, received)]
    layers = defaultdict(list)
    imbalance = [0] * (3*n+1)
    for i, t in enumerate(universe):
        s = rank(t)
        layers[s].append(i)
        imbalance[s] += residual[i]

    changes = defaultdict(int)
    for s in range(3*(n-K)+1):
        _, f, p = anchors[s]
        change = imbalance[s]
        changes[f,p] += change
        for j, u in enumerate(paths[p], s):
            imbalance[j] -= change
            residual[faces[f][0][u]] -= change
    require(not any(imbalance), 'unbalanced ranks')

    # A switch across a diamond moves weight between exactly two vertices
    # of the same rank. Prefer witnesses with the largest available reserve.
    moves = local_diamonds(paths, slots)
    neighbors = [{} for _ in universe]
    for f, (ids, multiplier, extras) in enumerate(faces):
        for (a, b), (_, p, q) in moves.items():
            i, j = ids[a], ids[b]
            if i >= j:
                continue
            extra = min(extras[slots[h]] if h in slots else 0 for h in (p, q))
            available = multiplier*(reserve+extra)
            if j not in neighbors[i] or neighbors[i][j][0] < available:
                neighbors[i][j] = available, f, p, q
                neighbors[j][i] = available, f, q, p
    for layer in layers.values():
        root = max(layer, key=target.__getitem__)
        queue, seen, tree = deque([root]), {root}, []
        while queue:
            i = queue.popleft()
            for j, (_, f, p, q) in neighbors[i].items():
                if j not in seen:
                    seen.add(j)
                    queue.append(j)
                    tree.append((i,j,f,p,q))
        require(len(seen) == len(layer), 'disconnected type layer')
        for i,j,f,p,q in reversed(tree):
            change = residual[j]
            changes[f,p] -= change
            changes[f,q] += change
            residual[i] += change
            residual[j] = 0

    # Apply the actual changes to the independently retained original
    # incidence vector and total price. Every unchanged path has a reserve.
    for (f,p), change in changes.items():
        ids, multiplier, extras = faces[f]
        extra = extras[slots[p]] if p in slots else 0
        require(multiplier*(reserve+extra)+change > 0, 'nonpositive path price')
        paid += change
        for u in paths[p]:
            received[ids[u]] += change
    require(received == target and paid == cost, 'incorrect normalized path cover')


def splits(dimensions):
    for n in range(38, 204):
        possible = [(a,n-a) for a in dimensions if n-a in dimensions and n-a >= max(K,a)]
        require(bool(possible), f'missing split for {n}')
        a,b = min(possible)
        left, right = phase_sizes(a, PERIOD), phase_sizes(b, PERIOD)
        peak = phase_sizes(n, PERIOD)[(3*n//2) % PERIOD]
        require(sum(x*y for x,y in zip(sorted(left), sorted(right))) == peak,
                f'phase order at {n}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--block', type=int, help='check just this normalized block')
    parser.add_argument('--splits', action='store_true', help='check only the 166 finite splits')
    args = parser.parse_args()
    with gzip.open(DATA, 'rt') as stream:
        data = json.load(stream)
    normal = set(map(int, data['normal'])) | set(map(int, data['lift']))
    if args.block is not None:
        require(args.block in normal, 'unknown certificate dimension')
        verify(args.block, data)
        print(f'Verified all path incidences in dimension {args.block}.')
    else:
        if not args.splits:
            for b in sorted(normal):
                verify(b, data)
                print(f'Verified normalized block {b}.', flush=True)
        splits(normal | set(range(K+1)))
        print('Verified every split from dimension 38 through 203.')
