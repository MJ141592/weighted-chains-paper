"""Check a separating functional for normalized four-letter fibre chains."""
import argparse
import gzip
import json
from math import comb, lcm, prod
from pathlib import Path


from d3_first_diagonal import rank, rank_sizes, types


def verify(file):
    k, n = 9, 81
    paths = list(types(k))
    widths = rank_sizes(k)
    multiple = lcm(*widths)
    with gzip.open(file, 'rt') as source:
        rows = json.load(source)
    masses = {}
    for row, weight in rows:
        t = tuple(row)
        if len(t) != 4 or min(t) < 0 or sum(t) != n or t in masses or not isinstance(weight, int):
            raise ValueError("invalid type or coefficient")
        if rank(t) not in (121, 122) and (weight > 0 or t not in ((0,42,39,0), (0,39,42,0))):
            raise ValueError("outside the two allowed test words")
        masses[t] = weight
    columns = {}
    for t, weight in masses.items():
        for u in paths:
            ways = prod(comb(x,y) for x,y in zip(t,u))
            if ways:
                key = (rank(t) - rank(u), t[1]+t[3]-u[1]-u[3])
                columns[key] = columns.get(key,0) + weight * ways * (multiple // widths[rank(u)])
    if min(columns.values()) < 0 or sum(masses.values()) >= 0:
        raise ValueError("invalid separating functional")
    print(f"{len(masses)} types; coefficient sum {sum(masses.values())}; "
          f"checked {len(columns)} exterior rank and odd-count pairs")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', nargs='?', type=Path, default=Path(__file__).with_name('d3-parity-obstruction-81.json.gz'))
    verify(parser.parse_args().certificate)
