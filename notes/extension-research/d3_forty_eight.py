"""Verify the rational path cover for all labelled families at (40, 8)."""
import gzip
import json
from math import comb, lcm, prod
from pathlib import Path

def types(n):
    for a in range(n + 1):
        for b in range(n - a + 1):
            for c in range(n - a - b + 1):
                yield a, b, c, n - a - b - c

def rank(t):
    return t[1] + 2 * t[2] + 3 * t[3]

def layers(n):
    v = [1]
    for _ in range(n):
        v = [sum(v[max(0, i - 3): i + 1]) for i in range(len(v) + 3)]
    return v

def verify():
    n, k, middle, modulus = 40, 8, 60, 25
    filename = Path(__file__).with_name('d3-forty-eight.json.gz')
    with gzip.open(filename, 'rt') as stream:
        witness = json.load(stream)
    denominator, values = witness['den'], witness['num']
    assert type(denominator) is int and denominator > 0
    assert all(type(w) is int and w > 0 for w in values)
    reps = [z for z in types(n-k) if z <= z[::-1]]
    assert len(reps) == len(values) == 3281
    weights = dict(zip(reps, values, strict=True))
    sizes = layers(k)
    common = lcm(*sizes)
    target = denominator * comb(n, k) * common
    coeff = {z: weights[min(z,z[::-1])] * sizes[(middle-rank(z)) % modulus]
             for z in types(n-k)}
    active = [(u, common // sizes[rank(u)]) for u in types(k)]
    choose = [[comb(a,b) if a >= b else 0 for b in range(k+1)] for a in range(n+1)]
    margin = None
    count = 0
    for t in types(n):
        if t > t[::-1]:
            continue
        coverage = 0
        for u, ratio in active:
            z = tuple(a-b for a,b in zip(t,u))
            if min(z) < 0:
                continue
            coverage += coeff[z] * ratio * prod(choose[a][b] for a,b in zip(t,u))
        gap = target-coverage if rank(t) % modulus == middle % modulus else coverage-target
        if gap <= 0:
            raise ValueError((t, gap))
        count += 1
        margin = gap if margin is None else min(margin, gap)
    assert count == 6181
    answer = sum(layers(n)[middle % modulus::modulus])
    assert answer == 68147782568498582144208
    print(f'Verified {count} type representatives and {len(values)} positive coefficients.')
    print(f'Minimum strict margin {margin}/{target}.')
    print(f'Unique optimum {answer}, rank {middle % modulus} modulo {modulus}.')

if __name__ == '__main__':
    verify()
