"""Certify five consecutive phases around a middle rank by integer flows."""

import argparse
from math import lcm
import sys

from d3_bit_grid_121 import require, saturates
from d3_labelled_three_phase import phase_types, successors, verify as verify_middle_triple


def move(counts, source, target, amount=1):
    result = list(counts)
    result[source] -= amount
    result[target] += amount
    return tuple(result)


def reset_path(source, k, step):
    """All three ordinary rises use the same distinguished reset coordinate."""
    target = move(source, 3, 0, k)
    return [move(source, 3, 3 - step + slot) if slot <= step
            else move(target, 0, slot - step - 1) for slot in range(5)]


def verify(n, k):
    require(4 <= k <= n, 'four ordinary moves must lie in a k-face')
    start = 3 * n // 2 - 2
    phases = [phase_types(n, k, start + j) for j in range(5)]
    widths = [sum(phase.values()) for phase in phases]
    peak = max(widths)
    require(widths[0] < peak and widths[4] < peak and widths[2] == peak,
            'expected two strict outer endpoints and a central peak')

    def inflate(j, t):
        return j in (0, 4) or max(abs(4*x - n) for x in t) <= 4*k

    volumes = [sum(m for t, m in phase.items() if inflate(j, t))
               for j, phase in enumerate(phases)]
    require(min(volumes) > 0, 'empty inflation region')
    unit = 100*lcm(n, *volumes)
    mass = [{t: w*(unit + (peak-widths[j])*(unit//volumes[j])*inflate(j, t))
             for t, w in phase.items()} for j, phase in enumerate(phases)]
    require(all(sum(law.values()) == peak*unit for law in mass), 'unequal phase totals')
    floors = [{} for _ in range(4)]
    caps = [{} for _ in range(4)]
    # A positive discount near the two-dimensional face with few zeros
    # and threes allows ordinary flow to reach words there.
    def discount(t):
        return min(100, max(12, 100*(max(t[0], t[3])-k)//max(1, n//7)))

    for j in range(4):
        for t, w in phases[j].items():
            if t[3] < k:
                continue
            path = reset_path(t, k, j)
            b = path[j+1]
            left = w*t[3]*(unit//n) if j else mass[j][t]
            right = phases[j+1][b]*b[0]*(unit//n) if j < 3 else mass[j+1][b]
            cap = min(left, right)*min(discount(t), discount(b))//100
            caps[j][t] = cap
            for i, (p, q) in enumerate(zip(path, path[1:])):
                require(p in phases[i] and q in phases[i+1], 'path left its phase')
                if i == j:
                    continue
                require((p, q) not in floors[i], 'ordinary edge requested twice')
                require((q, False) in successors(p, k), 'invalid marked ordinary step')
                floors[i][p, q] = cap

    sys.setrecursionlimit(max(sys.getrecursionlimit(), 4*max(map(len, phases)) + 100))
    for i in range(4):
        left, right = dict(mass[i]), dict(mass[i+1])
        for (t, b), floor in floors[i].items():
            left[t] -= floor
            right[b] -= floor
        require(min(left.values()) >= 0 and min(right.values()) >= 0, 'reservations exceed mass')
        supply, edges = {}, []
        for t, available in left.items():
            cap = min(available, caps[i].get(t, 0))
            supply[t, False] = available - cap
            supply[t, True] = cap
            for b, reset in successors(t, k):
                if not reset:
                    edges.append(((t, False), b))
                if cap:
                    edges.append(((t, True), b))
        require(saturates(edges, supply, right), f'unsaturated transport {i+1} at {(n, k)}')
    # The uniformly inflated outer phases must be empty at equality.
    # Replay both the triangle bound and the tied-side rigidity test.
    verify_middle_triple(n, k)
    print(f'Five consecutive phases verified for n={n}, k={k}, peak={peak}.', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('k', type=int)
    args = parser.parse_args()
    verify(args.n, args.k)
