"""Complete the two-sided path cover and check connectivity for d=23."""

import gzip
import subprocess
import sys
from pathlib import Path

from four import matching


def check(output):
    rows = iter(output.splitlines())
    checked, offset, root, n, k = map(int, next(rows).split())
    assert checked == 978931 and offset == 1017900
    labels = [tuple(map(int, next(rows).split())) for _ in range(n)]
    budget = {x: w for x, w, _ in labels}
    exceptional = {x for x, _, paired in labels if paired}
    assert len(exceptional) == 3
    assert len(budget) == n and sum(budget.values()) == 2 * 97723269
    graph = {x: set() for x in budget if x < offset and x not in exceptional}
    left = {x: w << 64 for x, w in budget.items()}
    edges = set()
    for _ in range(k):
        x, y, v, e = map(int, next(rows).split())
        assert x <= y and x < offset and v > 0
        if x in graph and y in graph:
            graph[x].add(y)
            graph[y].add(x)
        # Cover the unordered edge weight in units of 2^-64, rounded up.
        w = (v << (e + 64)) if e >= -64 else 1 + ((v - 1) >> (-64 - e))
        left[x] -= w
        left[y] -= w
        edges.update(((x, y), (y, x)))
    assert next(rows, None) is None

    # The balanced orbit contains adjacent words of ranks 80 and 81.
    assert root in graph[root]
    seen = {root}
    queue = [root]
    for x in queue:
        for y in graph[x] - seen:
            queue.append(y)
            seen.add(y)
    assert len(seen) == len(graph), (len(seen), len(graph))
    assert min(left.values()) >= 0
    matching(left, left, sorted(edges))
    print(
        f"Verified {checked} outside orbits, {k} links and {len(graph)} connected common types."
    )
    print("Maximum 97723269. Best residue 97723024.")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 odd.py path/to/odd")
    exe = Path(sys.argv[1]).resolve()
    with gzip.open(Path(__file__).with_name("odd.txt.gz"), "rb") as f:
        result = subprocess.run(
            [str(exe)], input=f.read(), stdout=subprocess.PIPE, check=True
        )
    check(result.stdout)


if __name__ == "__main__":
    main()
