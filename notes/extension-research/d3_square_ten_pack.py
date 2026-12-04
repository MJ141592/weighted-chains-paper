"""Prepare the exterior integer literals for Lean's critical-square replay."""

import gzip
import json
from math import factorial, prod
from pathlib import Path
from sys import argv

from d3_first_diagonal import rank, rank_sizes, types


def write_exterior(directory):
    directory.mkdir(parents=True, exist_ok=True)
    with gzip.open(Path(__file__).with_name("d3-square-100.json.gz"), "rt") as stream:
        numerators = json.load(stream)["numerators"]
    exterior = list(types(90))
    weights = dict(zip((z for z in exterior if z <= z[::-1]), numerators, strict=True))
    widths = rank_sizes(10)
    factorials = [factorial(i) for i in range(91)]
    rows = [bytearray(64 * ((90 - a) * 101 + 1)) for a in range(91)]
    for z in exterior:
        a, b, c, _ = z
        multiplicity = factorials[90] // prod(factorials[i] for i in z)
        value = multiplicity * weights[min(z, z[::-1])] * widths[(26 - rank(z)) % 31]
        index = (101 * b + c) * 64
        rows[a][index:index + 64] = value.to_bytes(64, "little")
    for a, row in enumerate(rows):
        (directory / f"{a}.bin").write_bytes(row.rstrip(b"\x00"))


if __name__ == "__main__":
    write_exterior(Path(argv[1]))
