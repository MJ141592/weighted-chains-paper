"""Replay full-face certificates using exact integers and python-flint.

Run without arguments to verify every stored pair, or give a single n and k.
"""
import argparse
from collections import Counter
import gzip
import json
from math import comb, lcm, prod
from pathlib import Path

from d3_first_diagonal import complete_weights, full_support, multiplicity, rank, rank_sizes, types
from d3_first_diagonal import verify as verify_uniform

DATA = Path(__file__).with_name("d3-mixed-face-covers.json.gz")


def visits(k, schedule):
    """Visit counts on a saturated path and on its reflected reverse."""
    word = [0] * k
    counts = Counter()
    for i in [None, *schedule]:
        if i is not None:
            word[i] += 1
        u = tuple(word.count(d) for d in range(4))
        counts[u] += 1
        counts[u[::-1]] += 1
    if word != [3] * k or sum(counts.values()) != 2*(3*k+1):
        raise ValueError('invalid local chain')
    return counts


def verify_mixed(n, k, witness):
    local = list(types(k))
    exteriors = list(types(n-k))
    words = [t for t in types(n) if t <= t[::-1]]
    row_id = {t:i for i,t in enumerate(words)}
    outside_id = {z:i for i,z in enumerate(z for z in exteriors if z <= z[::-1])}
    columns = len(outside_id)
    widths = rank_sizes(k)
    full_support(k, widths)
    period = len(widths)
    lower, upper = 3*n//2, (3*n+1)//2
    peaks = {lower % period, upper % period}
    serial = [i for i in range(k) for _ in range(3)]
    waves = list(range(k))*3
    pairs = [i for start in range(0,k,2) for _ in range(3)
             for i in range(start,min(k,start+2))]
    traced = [visits(k, schedule) for schedule in (serial, waves, pairs)]
    scale = lcm(*widths, *(2*multiplicity(u) for u in local))
    table = [(u, [scale//widths[rank(u)],
                  *(trace[u]*(scale//(2*multiplicity(u))) for trace in traced)])
             for u in local]

    rows = [{} for _ in words]
    for z in exteriors:
        j = outside_id[min(z,z[::-1])]
        f = widths[(lower-rank(z)) % period] + widths[(upper-rank(z)) % period]
        for u, factors in table:
            t = tuple(a+b for a,b in zip(z,u))
            if t not in row_id:
                continue
            ways = f*prod(comb(a,b) for a,b in zip(t,u))
            row = rows[row_id[t]]
            for law, factor in enumerate(factors):
                if factor:
                    col = j+law*columns
                    row[col] = row.get(col,0) + ways*factor

    target = 2*comb(n,k)*scale
    den, prices = complete_weights(rows, 4*columns, target, witness)
    if den <= 0 or min(prices) <= 0:
        raise ValueError('nonpositive face price')
    for t, row in zip(words,rows):
        coverage = sum(prices[j]*a for j,a in row.items())
        if rank(t) % period in peaks:
            if coverage != den*target:
                raise ValueError(f'nonunit central coverage at {t}')
        elif coverage <= den*target:
            raise ValueError(f'insufficient outside coverage at {t}')

    # Every supported chain contains precisely one word of each phase.
    # Its cost therefore equals the sum of coverages on one central phase.
    ordinary = rank_sizes(n)
    phase = [sum(ordinary[r::period]) for r in range(period)]
    if {r for r,w in enumerate(phase) if w == max(phase)} != peaks:
        raise ValueError('incorrect peak residues')
    print(f'n={n}, k={k}: {len(words)} reflection orbits, maximum {max(phase)}, '
          f'extremal residues {sorted(peaks)}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('pair', nargs='*', type=int, metavar='N K')
    args = parser.parse_args()
    with gzip.open(DATA, 'rt') as f:
        data = json.load(f)
    if len(args.pair) not in (0,2):
        parser.error('give either n and k or no arguments')
    keys = ([','.join(map(str,args.pair))] if args.pair else
            sorted(data, key=lambda s: tuple(map(int,s.split(',')))))
    for key in keys:
        n,k = map(int,key.split(','))
        law, witness = data[key]
        if law == 'uniform':
            verify_uniform(k,witness,n)
        elif law == 'mixed':
            verify_mixed(n,k,witness)
        else:
            raise ValueError(f'unknown path law {law!r}')


if __name__ == '__main__':
    main()
