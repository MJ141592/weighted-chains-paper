"""Check finite chain-cover certificates for all n >= k. Python 3.10+, no dependencies."""

import json
import lzma
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement as types
from pathlib import Path


# (k, d, number of reserved factors of S)
CASES = [(2, 4, 1), (3, 4, 1), (4, 4, 2), (5, 4, 3),
         (2, 5, 0), (2, 6, 1), (3, 6, 0)]


def product(x, y):
    """Multiply monomials, stored as sorted tuples of digit indices."""
    return tuple(sorted(x + y))


def times_s(poly, d):
    result = Counter()
    for x, weight in poly.items():
        for a in range(d + 1):
            result[product(x, (a,))] += weight
    return result


def graph(k, d):
    b = k * d - 1
    vertices = range(0, b + 1, 2 if d % 2 == 0 else 1)
    return {
        i: {j: (i + d - j) // 2 for j in vertices
            if abs(i - d) <= j <= min(i + d, 2 * b - i - d)
            and (i + d - j) % 2 == 0}
        for i in vertices
    }


def cycles(edges, mask, start):
    """Yield the remaining mask and the labels for each cycle through start."""
    def visit(i, unused, labels):
        for j, a in edges[i].items():
            if j == start:
                yield unused, labels + (a,)
            elif j in unused:
                yield from visit(j, unused - {j}, labels + (a,))

    yield from visit(start, mask - {start}, ())


def reachable(edges, order, d):
    seen = set()
    pending = [frozenset()]
    while pending:
        w = pending.pop()
        if w in seen:
            continue
        seen.add(w)
        if len(w) == len(order):
            continue
        v = next(i for i in order if i not in w)
        larger = w | {v}
        pending.append(larger)
        for smaller, labels in cycles(edges, larger, v):
            assert len(smaller) + len(labels) == len(larger)
            assert 2 * sum(labels) == d * len(labels)
            pending.append(smaller)
    return seen


def increments(x, d):
    for i, a in enumerate(x):
        if a < d and (i == len(x) - 1 or x[i + 1] > a):
            yield x[:i] + (a + 1,) + x[i + 1:]


def check_flow(k, d, q, cap, poly, denominator, weights, positive, exact):
    """Check each frozen network and recover the coefficients of its path sum."""
    assert type(denominator) is int and denominator > 0
    assert all(type(w) is int and w >= int(positive) for w in weights)
    digits = range(d + 1)
    free = min(k, q)
    assert free > 0
    start, end = (0,) * free, (d,) * free
    middle = d // 2 if d % 2 == 0 else -1
    arcs = [(x, y, max(1, x.count(middle), y.count(middle)))
            for x in types(digits, free) for y in increments(x, d)]
    mass = Counter()
    stream = iter(weights)
    for u in types(digits, q - free):
        room = cap - u.count(middle)
        balance = Counter()
        for x, y, needed in arcs:
            if needed > room:
                continue
            a = next(stream)
            balance[x] -= a
            balance[y] += a
            mass[product(u, x)] += a
        mass[product(u, end)] += balance[end]
        assert balance[start] == -balance[end]
        assert all(b == 0 for x, b in balance.items() if x not in (start, end))
    assert next(stream, None) is None

    m = k * d + 1
    centre = {(q * d // 2) % m, ((q * d + 1) // 2) % m}
    for x in types(digits, q):
        excess = mass[x] - denominator * poly[x]
        assert excess >= 0, (x, excess)
        if exact or sum(x) % m in centre:
            assert excess == 0, (x, excess)


def verify(k, d, p):
    edges = graph(k, d)
    loops = frozenset(i for i in edges if i in edges[i])
    order = sorted(edges, key=lambda i: (i in loops, i))
    prefix = {frozenset(order[:i]) for i in range(len(order) + 1)}
    full = frozenset(order)
    assert 0 <= p <= k and p + len(full - loops) >= k
    assert bool(loops) == (d % 2 == 0)
    required = reachable(edges, order, d)
    assert prefix <= required

    @cache
    def minor(mask):
        if not mask:
            return Counter({(): 1})
        v = min(mask)
        result = times_s(minor(mask - {v}), d)
        for smaller, labels in cycles(edges, mask, v):
            for x, w in minor(smaller).items():
                result[product(x, labels)] -= w
        return result

    # The same polynomial with the same cap can use the same flow.
    def signature(mask):
        terms = frozenset((x, w) for x, w in minor(mask).items() if w)
        return len(mask), len(mask & loops), terms

    groups = {}
    for mask in required:
        if len(mask) + p == 0:
            continue  # The empty path at the empty word has weight one.
        groups.setdefault(signature(mask), set()).add(mask)

    path = Path(__file__).with_name(f"cover-{k}-{d}.json.xz")
    with lzma.open(path, "rt") as f:
        a, b, reserve, data = json.load(f)
    assert (a, b, reserve) == (k, d, p)
    entries = 0
    for vertices, denominator, weights in data:
        mask = frozenset(vertices)
        assert mask in required
        group = groups.pop(signature(mask))
        q = len(mask) + p
        poly = minor(mask)
        for _ in range(p):
            poly = times_s(poly, d)
        check_flow(k, d, q, q - len(mask & loops), poly, denominator, weights,
                   positive=bool(group & prefix), exact=(full in group))
        entries += len(weights)
    assert not groups
    print(f"k={k}, d={d}, p={p}   {len(required)} masks, {len(data)} flows, "
          f"{entries:,} arc weights   OK", flush=True)
    minor.cache_clear()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that certificate checks are enabled")
    for case in CASES:
        verify(*case)
