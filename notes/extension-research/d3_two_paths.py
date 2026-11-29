"""Check the square-path certificates in the four-letter cube with Python integers.

Run python3 notes/extension-research/d3_two_paths.py. The certificate contains
one five-entry row per outside type, in lexicographic order. No solver or
third-party library is needed. See d3-path-polynomials.tex for the proof.
"""
from collections import defaultdict
from itertools import combinations
from math import factorial, prod
from pathlib import Path


def types(n):
    for a in range(n + 1):
        for b in range(n - a + 1):
            for c in range(n - a - b + 1):
                yield a, b, c, n - a - b - c


def multiplicity(t):
    return factorial(sum(t)) // prod(factorial(v) for v in t)


def rank(t):
    return t[1] + 2*t[2] + 3*t[3]


def path_traces():
    """Keep the distinct unordered traces in first horizontal-step order."""
    traces = {}
    for horizontal in combinations(range(6), 3):
        a = b = 0
        path = [(a, b)]
        for step in range(6):
            if step in horizontal:
                a += 1
            else:
                b += 1
            path.append((a, b))
        trace = tuple(tuple((a == d) + (b == d) for d in range(4)) for a, b in path)
        traces[trace] = traces.get(trace, 0) + 1
    if list(traces.values()) != [2, 2, 4, 4, 8]:
        raise ValueError("incorrect square-path enumeration")
    return traces


def verify(n, rows, traces):
    mass = defaultdict(int)
    total = 0
    for z in types(n - 2):
        weights = [int(v) for v in next(rows).split()]
        if len(weights) != len(traces) or min(weights) <= 0:
            raise ValueError(f"invalid weights at n={n}, z={z}")
        total += sum(weights)
        for trace, w in zip(traces, weights):
            for active in trace:
                t = tuple(a + b for a, b in zip(z, active))
                mass[t] += w
    central = (3*n // 2) % 7
    population = list(types(n))
    optimum = sum(multiplicity(t) for t in population if rank(t) % 7 == central)
    for t in population:
        lower = total * multiplicity(t)
        actual = optimum * mass[t]
        if actual < lower or (rank(t) % 7 == central and actual != lower):
            raise ValueError(f"failed covering inequality at n={n}, t={t}")
        if n == 12:
            # After scaling the minimum coverage to one, the maximum is at most 250/249.
            if 249*actual > 250*lower:
                raise ValueError(f"failed fractional packing bound at t={t}")
    return optimum


def main():
    path = Path(__file__).with_name("d3-two-path-masses.txt")
    traces = path_traces()
    with path.open() as rows:
        for n in range(2, 27):
            if next(rows).strip() != str(n):
                raise ValueError(f"missing dimension {n}")
            maximum = verify(n, rows, traces)
            print(f"n={n:2}: certified maximum {maximum:,}")
        if next(rows, None) is not None:
            raise ValueError("unexpected trailing data")


if __name__ == "__main__":
    main()
