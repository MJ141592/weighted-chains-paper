"""Verify the two diagonals n=2k+7 and n=2k+8.

The fibre reconstructions use python-flint. The endpoint and strip
comparisons use integer and rational arithmetic from the standard library.
"""
import gzip
import json
from pathlib import Path

from d3_seven_thirds import central_widths, exact_strip, exact_walk_toll
from d3_sixth_diagonal import terminal_gain


def endpoint_types(b):
    """Reflected exceptions to an all-two word outside the optimal middle columns."""
    h = (b - 1) // 2
    exceptions = set()
    for rises in range(1, h + 1):
        for t in range(rises + 1):
            j = rises - t
            for row in range(3*j + 1):
                threes, remainder = divmod(row, 3)
                zeros = j - (row+2)//3
                for y in range(h-j-t-threes+1):
                    exceptions.add((t+threes, y+int(remainder == 2), t+zeros))
    return sorted(exceptions)


def main():
    from d3_first_diagonal import verify as verify_fibre

    with gzip.open(Path(__file__).with_name('d3-seventh-eighth-bases.json.gz'), 'rt') as stream:
        bases = json.load(stream)
    widths = central_widths(23)
    for b, first_grid in ((7, 20), (8, 18)):
        for k in range(7, first_grid):
            n = 2*k+b
            verify_fibre(k, bases[f'{n},{k}'], n)
        for k in range(first_grid, 3*b):
            n = 2*k+b
            toll = exact_walk_toll(k, n)
            deficit = min(terminal_gain(k, n, (0,)*z+(1,)*o+(3,)*t, widths)
                          for z, o, t in endpoint_types(b))
            if deficit <= toll:
                raise ArithmeticError(f'insufficient deficit at {(n, k)}')
            for rises in range(1, (b-1)//2+1):
                for t in range(rises+1):
                    for p in (0, 2):
                        loss, outside = exact_strip(k, b, rises-t, t, p)
                        if loss <= outside:
                            raise ArithmeticError(f'insufficient gap at {(n, k, rises-t, t, p)}')
            print(f'n={n}, k={k}: deficit >= {int(deficit)} > {toll}; all strip gaps pass.')


if __name__ == '__main__':
    main()
