"""Prepare integer witnesses for the eleventh-square Lean certificate.

All addresses, membership tests, prices and bounds are verified in the kernel.
The independent verifier also runs without Lean or the literal generator.
"""

from array import array
from collections import Counter
from math import lcm
from pathlib import Path
import gzip
import json
import sys

import d3_square_eleven as cert


def word_code(t):
    return t[0] + 128*t[1] + 16384*t[2]


def encode_clique(row):
    """Choose 110 common digits and record the remaining words by local rank."""
    exterior = []
    remaining = 110
    for capacity in map(min, zip(*row)):
        count = min(capacity, remaining)
        exterior.append(count)
        remaining -= count
    if remaining:
        raise ValueError("no common exterior")
    slots = 0
    for t in row:
        u = tuple(a-b for a,b in zip(t,exterior))
        digit = 1 + u[0] + 16*u[1] + 256*u[2]
        position = 12*cert.rank(u)
        if slots >> position & 4095:
            raise ValueError("repeated local rank")
        slots |= digit << position
    return word_code(exterior) | (slots << 21)


def append_integer(stream, value):
    data = value.to_bytes((value.bit_length()+7)//8,"little")
    stream.write(len(data).to_bytes(4,"little"))
    stream.write(data)


def fixed_records(path, rows, record_bits, block=32):
    """Write chunks of ordinary little-endian natural numbers."""
    with path.open("wb") as stream:
        for start in range(0,len(rows),block):
            value = 0
            for entry in reversed(rows[start:start+block]):
                if entry.bit_length() > record_bits:
                    raise ValueError((path,entry.bit_length(),record_bits))
                value = (value << record_bits) | entry
            append_integer(stream,value)


def folded_lists(path, rows):
    """Prefix each 32-cell chunk by its 33 addresses into the incidence list."""
    with path.open("wb") as stream:
        for start in range(0,len(rows),32):
            chunk = rows[start:start+32]
            values = []
            offsets = [0]
            for links in chunk:
                # Lowest entry is largest. Each subsequent ID is strictly smaller.
                values.extend(reversed(links))
                offsets.append(len(values))
            offsets.extend([len(values)]*(33-len(offsets)))
            if max(offsets) >= 65536:
                raise ValueError("oversize incidence chunk")
            packed=0
            for i in reversed(values):
                packed=(packed << 18) | (i+1)
            for offset in reversed(offsets):
                packed=(packed << 16) | offset
            append_integer(stream,packed)


def face_rows(path, n, weights):
    with path.open("wb") as stream:
        for a in range(n+1):
            data=bytearray(64*((n-a)*122+1))
            for b in range(n-a+1):
                for c in range(n-a-b+1):
                    pos=64*(122*b+c)
                    t=(a,b,c,n-a-b-c)
                    data[pos:pos+64]=weights.get(t,0).to_bytes(64,"little")
            data=data.rstrip(b"\x00")
            stream.write(len(data).to_bytes(4,"little"))
            stream.write(data)


def prepare(dest):
    dest.mkdir(parents=True,exist_ok=True)
    source=Path(__file__).with_name("d3-square-121.json.gz")
    universe=list(cert.types(121))
    index={t:i for i,t in enumerate(universe)}
    links=[array("I") for _ in universe]
    additional=Counter()
    edge_ids=[0]*len(universe)
    rows=[]
    def receive(row,price):
        i=len(rows)
        rows.append(encode_clique(row) | (price << 429))
        for t in row:
            links[index[t]].append(i)
            additional[t]+=price
        if len(row)==2:
            t,u=row
            if cert.rank(t)%34!=11:
                raise ValueError("left edge orientation")
            diff=[a-b for a,b in zip(t,u)]
            letter=diff.index(max(diff))
            shift=18*letter
            if (edge_ids[index[t]] >> shift) & ((1<<18)-1):
                raise ValueError("duplicate central edge")
            edge_ids[index[t]] |= (i+1) << shift
    cert.verify(source, receive)
    with gzip.open(source,"rt") as stream:
        data=json.load(stream)
    widths=[0]*34
    for u in cert.types(11):
        widths[cert.rank(u)]+=cert.mult(u)
    ext={}
    canonical=(z for z in cert.types(110) if z<=z[::-1])
    for z,num in zip(canonical,data["face"],strict=True):
        r=cert.rank(z)
        ext[z]=ext[z[::-1]]=cert.mult(z)*num*(widths[(11-r)%34]+widths[(12-r)%34])
    common=lcm(*widths)
    target=sum(cert.mult(t) for t in universe if cert.rank(t)%34==11)
    if common*sum(ext.values())+sum(x>>429 for x in rows)!=2*common*data["denominator"]*target:
        raise ValueError("total price is different from candidate size")
    fixed_records(dest/"rows.bin",rows,1024)
    fixed_records(dest/"edges.bin",edge_ids,72)
    folded_lists(dest/"links.bin",links)
    face_rows(dest/"exterior.bin",110,ext)
    face_rows(dest/"extra.bin",121,additional)
    print(f"Prepared {len(rows)} explicit clique rows.",flush=True)


if __name__=="__main__":
    prepare(Path(sys.argv[1]))
