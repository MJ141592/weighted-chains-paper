"""Check three fractional matching rules for all half sizes a >= 12.

A row records the capped source and values at the one or two positions
changed. Its numerator applies to each choice of those positions.
"""

import json
from itertools import combinations, combinations_with_replacement
from pathlib import Path

POSITIONS = range(7)
STEPS = {j: list(combinations(POSITIONS, j)) for j in (1, 2)}


def types(cap):
    return combinations_with_replacement(range(cap + 1), 7)


def cap_word(t):
    return "".join(str(min(i, 5)) for i in sorted(t))


def code(t, step):
    return "".join(str(min(t[i], 5)) for i in sorted(step, key=t.__getitem__))


def change(t, step, sign):
    return tuple(a + sign * (j in step) for j, a in enumerate(t))


def possible(t, r):
    # Without a capped digit, a is known exactly from |t|=a+r.
    return max(t) >= 5 or sum(t) - r >= 12


def inner(t, r):
    a = sorted(t)
    return sum(a[:-1]) >= 7 + r and sum(a[:-2]) >= 4 + r


def table(record):
    D, rows = record
    rule = {tuple(row[:-1]): row[-1] for row in rows}
    assert len(rule) == len(rows) and type(D) is int and D > 0
    assert all(type(v) is int and v > 0 for v in rule.values())
    return D, rule


def up(record, level):
    D, rule = table(record)
    used = set()
    sources = 0
    for t in types(5):
        if t.count(0) > 3 + level:
            continue
        length = 2 if t.count(0) == 4 else 1
        r = level - length
        if not possible(t, r) or not inner(t, r):
            continue
        sources += 1
        outgoing = 0
        for step in STEPS[length]:
            key = (cap_word(t), code(t, step))
            if key in rule:
                y = change(t, step, 1)
                assert inner(y, level) and y.count(0) <= 2
                used.add(key)
                outgoing += rule[key]
        assert outgoing == D
    assert used == set(rule)

    # A 6 represents any value at least 6. After subtracting one we
    # still know the predecessor with its entries capped at 5.
    targets = 0
    for y in types(6):
        if y.count(0) > 2 or not possible(y, level) or not inner(y, level):
            continue
        targets += 1
        incoming = 0
        for length in range(1, level + 2):
            for step in STEPS[length]:
                t = change(y, step, -1)
                if min(t) < 0:
                    continue
                incoming += rule.get((cap_word(t), code(t, step)), 0)
        assert incoming <= D
        if min(y) <= 5:
            assert incoming < D
    print(
        f"Up to offset {level} verified on {sources} source and {targets} target patterns."
    )


def variable(t, r):
    """The only outer sources allowed to have unit outgoing mass."""
    strings = {0: ("00111",), 1: ("00112", "01111")}
    return t[-2] >= 4 and cap_word(t)[:5] in strings[r]


def down(record):
    D, rule = table(record)
    used = set()
    sources = targets = 0
    for r in (0, 1):
        for t in types(5):
            if not possible(t, r) or inner(t, r) or t.count(0) > 2:
                continue
            sources += 1
            outgoing = 0
            for length in range(1, r + 2):
                for step in STEPS[length]:
                    key = (r, cap_word(t), code(t, step))
                    if key not in rule:
                        continue
                    # The capped digits never move in a downward step.
                    assert all(1 <= t[i] < 5 for i in step)
                    y = change(t, step, -1)
                    assert not inner(y, r - length)
                    if r - length == 0:
                        assert y.count(0) <= 3
                    used.add(key)
                    outgoing += rule[key]
            assert outgoing >= D
            if not variable(t, r):
                assert outgoing > D
    assert used == set(rule)
    for r in (-1, 0):
        for y in types(5):
            if not possible(y, r) or inner(y, r):
                continue
            targets += 1
            incoming = 0
            for length in range(1, 2 - r):
                for step in STEPS[length]:
                    t = change(y, step, 1)
                    incoming += rule.get((r + length, cap_word(t), code(t, step)), 0)
            assert incoming <= D
    print(f"Downward rule verified on {sources} source and {targets} target patterns.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    first, second, third = json.loads(
        Path(__file__).with_name("matching.json").read_text()
    )
    up(first, 0)
    up(second, 1)
    down(third)
