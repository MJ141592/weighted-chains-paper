"""Check the saved-face comparisons for n=2k+9,2k+10 and k>=18."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import accumulate, combinations, product
from math import comb, factorial, prod
from d3_fifth_diagonal import falling, widths
from d3_nine_quarters import strip_weights
from d3_seven_thirds import exact_strip, exact_walk_toll


@cache
def allocations(count, bins=4):
    if bins == 1:
        return [(count,)]
    return [(i,) + rest for i in range(count + 1)
            for rest in allocations(count - i, bins - 1)]


@cache
def block_profile(size, cap):
    """Count words below the cap at the upper middle rank by Hamming cost."""
    ordinary = size - sum(cap)
    zeros, ones, threes = cap
    loss = 2 * size - 2 * zeros - ones + threes - (3 * size + 1) // 2
    counts = [0] * (size + 1)
    for exceptional in product(*([range(2)] * ones + [range(4)] * threes)):
        used = sum(x > 0 for x in exceptional)
        left = loss - sum(exceptional)
        for i in range(max(0, (left + 1) // 2), min(ordinary, left) + 1):
            counts[used + i] += comb(ordinary, i) * comb(i, left - i)
    return counts


@cache
def capped_pairs(e, v, a, b, allowance):
    left = block_profile(e, a)
    right = list(accumulate(block_profile(v, b)))
    return sum(x * right[min(v, allowance - i)]
               for i, x in enumerate(left) if i <= allowance)


def grid_deficit(n, k, cap):
    e, v = k - k % 2, k - (k - n) % 2
    ell = (n - e - v) // 2
    sizes = (ell, ell, e, v)
    choices = [[p for p in allocations(c) if (digit >= 1 or p[0] == 0)
                and (digit >= 2 or p[1] == 0)]
               for digit, c in zip((0, 1, 3), cap)]
    total = 0
    for parts in product(*choices):
        fixed_one, fixed_two, first, second = groups = list(zip(*parts))
        if any(sum(g) > m for g, m in zip(groups, sizes)):
            continue
        fixed_cost = ell - fixed_one[1] + fixed_two[2]
        if not fixed_cost:
            continue
        placements = prod(falling(m, sum(g)) for m, g in zip(sizes, groups))
        for c, p in zip(cap, parts):
            placements *= factorial(c) // prod(factorial(i) for i in p)
        allowance = k - fixed_cost - v % 2
        total += placements * capped_pairs(e, v, first, second, allowance)

    u, w = widths(e), widths(v)
    c, d = 3 * e // 2, 3 * v // 2
    gap = sum((u[c-a] - u[c-a-1]) * (w[d-a] - w[d-a-1])
              for a in range((k - 1 - v % 2) // 2 + 1))
    return Fraction(total * gap, falling(n, sum(cap)) * u[c] * w[d])


def endpoint_caps(h, j, t):
    return {(t + r // 3, y + int(r % 3 == 2), t + j - (r + 2) // 3)
            for r in range(3 * j + 1) for y in range(h - j - t - r // 3 + 1)}


def check_strip(k, b, j, t, p):
    gap, outside = exact_strip(k, b, j, t, p)
    if gap > outside:
        return 0
    s, d = 2 * k + b - j - 2 * t, 3 * j
    length = k - j + 1
    start = (s + 1 - length) // 2
    w = strip_weights(s, p)
    largest = sorted(w, reverse=True)
    maximum = sum(largest[:d + 1])
    if maximum <= outside:
        raise ArithmeticError(('empty window', k, b, j, t, p))
    boundary = max(w[start - 1], w[start + length])
    checks = 0
    for count in range(1, d + 2):
        if maximum - sum(largest[:count]) > outside:
            continue
        for inside in combinations(range(start, start + length), count):
            loss = maximum - sum(w[i] for i in inside)
            if loss == 0 or loss > outside:
                continue
            left_end = inside[0] - (k - j) - 1
            right_start = inside[-1] + (k - j) + 1
            tails = sum(w[:max(0, left_end + 1)]) + sum(w[right_start:])
            if loss <= tails + (d + 1 - count) * boundary:
                raise ArithmeticError(('near tails', k, b, j, t, p, inside))
            checks += 1
    return checks


def ambient_tolls(n, k, h):
    walks = {(0, 0): 1}
    for _ in range(n):
        step = defaultdict(int)
        for (j, t), count in walks.items():
            if j + t < h:
                step[j + 1, t] += count
            if j:
                step[j, t] += count
                step[j - 1, t + 1] += count
        walks = step
    result = {}
    for (j, t), count in walks.items():
        s = n - j - 2 * t
        span, period = s + 3 * j, k + 2 * j + 1
        depths = (span // 2 - period, (span + 1) // 2 - period)
        coefficients = sum(comb(s, y) for z in depths
                           for y in range(max(0, z - 3 * j), min(z, s) + 1))
        result[j, t] = count * coefficients
    return result


def verify(k, b):
    n, h = 2 * k + b, (b - 1) // 2
    tolls = ambient_tolls(n, k, h)
    caps = {pair: endpoint_caps(h, *pair) for pair in tolls}
    strip_checks = sum(check_strip(k, b, j, t, p) for j, t in tolls for p in (0, 2))
    gains = {cap: grid_deficit(n, k, cap) for cap in set.union(*caps.values())}
    previous = exact_walk_toll(k, n - 2)
    budget = previous + sum(tolls.values())
    if budget != exact_walk_toll(k, n):
        raise ArithmeticError(('walk count', n, k))
    trace = []
    while True:
        pending = {cap for cap, gain in gains.items() if gain <= budget}
        trace.append((budget, len(pending)))
        if not pending:
            return trace, strip_checks
        reduced = previous + sum(tolls[i] for i in caps if caps[i] & pending)
        if reduced >= budget:
            raise ArithmeticError(('unpaid cap', n, k, reduced, sorted(pending)))
        budget = reduced


if __name__ == '__main__':
    for b in (9, 10):
        for k in range(18, (5 * b + 1) // 2):
            trace, checks = verify(k, b)
            print(f'n={2*k+b}, k={k}, (budget, pending)={trace}, tight strips={checks}')
