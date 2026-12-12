"""Verify the four-letter cube certificates with integer arithmetic."""

import json
import lzma
import subprocess
import sys
from collections import deque
from math import factorial, prod
from pathlib import Path


def types(n):
    for a in range(n, -1, -1):
        for b in range(n - a, -1, -1):
            for c in range(n - a - b, -1, -1):
                yield (a, b, c, n - a - b - c)


def rank(t):
    return t[1] + 2 * t[2] + 3 * t[3]


def mass(t):
    return factorial(sum(t)) // prod(factorial(x) for x in t)


def initial(z, k):
    # Use the leading 58 bits of a scaled integer.
    a = (mass(z) << (2 * k + 56)) // (3 * k + 1)
    shift = max(0, a.bit_length() - 58)
    return (a >> shift, shift - 56)


def matching(left, right, links, bypass=(), limits=None):
    # Dinic with arbitrary precision capacities.
    size = len(left) + len(right) + 2
    S = size - 2
    T = size - 1
    adj = [[] for _ in range(size)]

    def arc(i, j, w):
        a = [j, w, None]
        b = [i, 0, a]
        a[2] = b
        adj[i].append(a)
        adj[j].append(b)

    L = {x: i for i, x in enumerate(left)}
    R = {x: i + len(L) for i, x in enumerate(right)}
    for x, v in left.items():
        arc(S, L[x], v)
    for x, v in right.items():
        arc(R[x], T, v)
    total = sum(left.values())
    for x, y in links:
        cap = total if bypass else left[x]
        if limits:
            cap = min(cap, limits.get((x, y), cap))
        arc(L[x], R[y], cap)
    # Extra arcs allow a circulation to exceed a type's required mass.
    for x in bypass:
        arc(R[x], L[x], total)
    assert total == sum(right.values())
    while total:
        d = [size] * size
        d[S] = 0
        q = deque([S])
        while q:
            i = q.popleft()
            for j, a, _ in adj[i]:
                if a and d[j] == size:
                    d[j] = d[i] + 1
                    q.append(j)
        if d[T] == size:
            raise ValueError(
                ("flow deficit", total, len([1 for i in L.values() if d[i] < size]))
            )
        ix = [0] * size

        def send(i, w, d=d, ix=ix):
            if i == T:
                return w
            while ix[i] < len(adj[i]):
                f = adj[i][ix[i]]
                j, a, b = f
                if a and d[j] == d[i] + 1:
                    out = send(j, min(a, w))
                    if out:
                        f[1] -= out
                        b[1] += out
                        return out
                ix[i] += 1
            return 0

        while total and (paid := send(S, total)):
            total -= paid


def check(n, k, record, exe):
    assert 2 <= k <= n <= 200
    m = 3 * k + 1
    c = 3 * n // 2
    p, prob = record
    A = list(types(n))
    assert len(p) == len(A) and len(prob) == sum(
        1 for t in types(k) for j in range(3) if t[j]
    )
    assert all(type(x) is int and 0 < x <= 2**60 for x in p + prob)
    inp = [f"{n} {k}"]
    inp.extend(f"{x} -44" for x in p)
    inp.extend(f"{x} -36" for x in prob)
    inp.extend("{} {}".format(*initial(z, k)) for z in types(n - k))
    raw = subprocess.run(
        [str(exe)],
        input="\n".join(inp) + "\n",
        capture_output=True,
        text=True,
        check=True,
    )
    output = raw.stdout.splitlines()
    assert len(output) == len(A)
    # L and R are the unused capacities in units of 2^-64.
    edges = []
    L = {}
    R = {}
    need = {}
    for x, line in zip(A, output):
        r = (rank(x) - c) % m
        Z = list(map(int, line.split()))
        expected = (10 if n % 2 else 4) if r == 0 else 2
        assert len(Z) == expected
        if r > n % 2:
            m0 = mass(x)
            a, b = Z[:2]
            total = a << max(0, b)
            due = m0 << max(0, -b)
            assert 10000 * total > 10001 * due, x
            continue
        value = mass(x) << 64
        if not n % 2:
            a, b = Z[2:]
            assert (a << max(0, b + 64)) <= (value << max(0, -b - 64)), x
            continue
        if r == 1:
            R[x] = value
            continue
        L[x] = value
        for j, (a, b) in enumerate(zip(Z[2::2], Z[3::2])):
            move = 1 if j != 3 else k
            if x[j] < move:
                assert a == 0
                continue
            y = list(x)
            y[j] -= move
            y[(j + 1) % 4] += move
            y = tuple(y)
            edges.append((x, y))
            # Round the upper bound on this type edge up once more.
            w = (a << (b + 64)) if b >= -64 else 1 + ((a - 1) >> (-64 - b))
            L[x] -= w
            need[y] = need.get(y, 0) + w
    if n % 2:
        assert set(need) <= set(R)
        for x, v in need.items():
            R[x] -= v
        for x, v in list(L.items()) + list(R.items()):
            assert v >= 0, (x, v)
        matching(L, R, edges)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    if len(sys.argv) not in (2, 4):
        raise SystemExit("Usage: python3 four.py path/to/four [n k]")
    exe = Path(sys.argv[1]).resolve()
    records = {}
    pairs = []
    for filename, dimensions, divisor in [
        ("four.json.xz", range(71, 83), 5),
        ("through90.json.xz", range(83, 91), 6),
    ]:
        with lzma.open(Path(__file__).with_name(filename), "rt") as f:
            batch = json.load(f)
        expected = [
            (n, k) for n in dimensions for k in range(12, (n - 1) // divisor + 1)
        ]
        assert set(batch) == {f"{n},{k}" for n, k in expected}
        records.update(batch)
        pairs.extend(expected)
    if len(sys.argv) == 4:
        pairs = [tuple(map(int, sys.argv[2:]))]
    for n, k in pairs:
        check(n, k, records[f"{n},{k}"], exe)
        print(f"Verified n={n}, k={k}", flush=True)
    print(f"All {len(pairs)} checks passed.")


if __name__ == "__main__":
    main()
