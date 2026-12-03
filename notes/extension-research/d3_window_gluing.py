"""Check the obstruction to extending the two stored seven-residue witnesses.

Run from the repository root with `python3 -B notes/extension-research/d3_window_gluing.py`.
Only integer arithmetic and the standard library are used.
"""
import gzip
import json
from pathlib import Path

from d3_phase_exchange import rank_layers
from d3_residue_windows import decode


# Each type has absolute rank 97, in residue 13.
CUT = {
    (33, 15, 17, 16), (33, 16, 15, 17), (33, 17, 13, 18),
    (34, 14, 16, 17), (34, 15, 14, 18), (34, 16, 12, 19),
    (34, 17, 10, 20), (35, 13, 15, 18), (35, 14, 13, 19),
    (36, 12, 14, 19), (36, 13, 12, 20), (36, 14, 10, 21),
    (37, 12, 11, 21),
}


def can_reach_cut(path, k):
    for a in range(4):
        u = list(path[-1]); amount = k if a == 3 else 1
        if u[a] < amount:
            continue
        u[a] -= amount
        u[(a + 1) % 4] += amount
        if tuple(u) not in CUT:
            continue
        trace = path + [tuple(u)]
        for prev, nxt in zip(trace, trace[1:]):
            if nxt[3] < prev[3]:
                # This reset changes all k moving coordinates. Every word of
                # the clique must contain the same n-k exterior digits.
                exterior = prev[:3] + (prev[3] - k,)
                if any(x < y for t in trace for x, y in zip(t, exterior)):
                    break
        else:
            return True
    return False


def verify():
    certificate = Path(__file__).with_name('d3-window-81.json.gz')
    with gzip.open(certificate, 'rt') as source:
        data = json.load(source)
    n, k, width = (data[key] for key in ('n', 'k', 'width'))
    if (n, k, width) != (81, 9, 7):
        raise ValueError('expected the seven-residue (81,9) witness')
    layers = rank_layers(n)
    counts = {t: w for layer in layers for t, w in layer.items()}
    scale = data['scale']
    central_budget = scale * sum(sum(x.values()) for x in layers[9::28])
    total = reflected = extendable = 0
    for key, coefficient in data['records']:
        p = decode(key, n, k, width)
        w = coefficient * data['factor'] * min(counts[t] for t in p)
        total += w
        if p[0][::-1] in CUT:
            reflected += w
        if can_reach_cut(p, k):
            extendable += w
    residual = central_budget - total
    demand = 2 * scale * sum(counts[t] for t in CUT)
    capacity = reflected + extendable + 2 * residual
    if residual < 0 or capacity >= demand:
        raise ValueError('the chosen cut does not obstruct the symmetric extension')
    print(f'Fixed seven-residue witnesses fail the rank-97 cut on {len(CUT)} types.')
    print(f'Doubled scaled demand exceeds available mass by {demand - capacity}.')


if __name__ == '__main__':
    verify()
