"""Shared helpers for the converter lane (rule110-conv.md).

A run: the front's exact eventual pattern (state 3 or 4, depth 700, the
left lane's build_chain), ether, then junk (a cell string inserted at an ES
phase boundary `d` cells past the pattern), ether, a wall `L` cells on.
Rows are ints with bit 0 the wall cell, so a cell's absolute x (its index in
the initial string) is fixed: x = n - 1 - bit.

`snap(x, t)` identifies every defect between `lo` and the wall as a world
line (the swap lane's st.py library via srclib.identify_str): stream objects
are 'A~w2#..' (the five-A object), single A's 'A'.

`output(ids)`: the run of single A's right of the rightmost non-A object,
newest (left) first, with exact gap vectors and classes.
"""
import os
import sys
import random
HERE = os.path.dirname(os.path.abspath(__file__))
for sub in ('left', 'source', 'swap'):      # swap's st.py first (eventd has its own)
    sys.path.insert(0, os.path.join(HERE, '..', sub))
import st                                            # noqa: E402
from st import LIB                                   # noqa: E402
import srclib                                        # noqa: E402
from srclib import identify_str, kclass, good_cyclic, G_PAIRS  # noqa: E402,F401
from chain import build_chain                        # noqa: E402
from r110 import ES                                  # noqa: E402

D_FRONT = 700
_BASE = {}


def base_row(state, L):
    key = (state, L)
    if key not in _BASE:
        row, pos = build_chain(state, D_FRONT, [], L + 400)
        _BASE[key] = row
    return _BASE[key]


def make(state, junk, d=200, L=8000):
    """Row with `junk` inserted at the first ES boundary >= D_FRONT + d.
    Returns (row, i) with i the junk's first cell."""
    row = base_row(state, L + d + len(junk) + 400)
    i = D_FRONT + d
    while row[i:i + 14] != ES:
        i += 1
    row = row[:i] + junk + row[i:]
    end = i + len(junk) + L
    while row[end] != '1':
        end += 1
    return row[:end + 1], i


def stepw(x):
    return (x ^ (x << 1)) | (x & ~(x >> 1))


def evolve(row, times):
    """Run the row; return {t: int} at the requested times."""
    x = int(row, 2)
    n = len(row)
    times = sorted(set(times))
    out = {}
    t = 0
    for T in times:
        while t < T:
            x = stepw(x)
            t += 1
        out[T] = x
    return out, n


def snap(xv, n, t, lo, margin=30):
    """Identify defects of the int row xv (wall at bit 0, absolute x =
    n - 1 - bit) from absolute x = lo to the wall minus margin."""
    W = xv.bit_length()
    s = format(xv, '0%db' % W)
    x_lo = n - W
    a = max(0, lo - x_lo)
    return identify_str(s, t, x_lo, a, len(s) - margin)


def is_stream(name):
    return name.startswith('A~w2#')


def output(ids):
    """Single A's right of the rightmost non-A object: list of (v, x) left to
    right, gap vectors (right minus left) and classes, left to right."""
    last = -1
    for i, (nm, v, ab) in enumerate(ids):
        if nm != 'A':
            last = i
    run = [(v, ab[0]) for nm, v, ab in ids[last + 1:]]
    gaps = [(b[0][0] - a[0][0], b[0][1] - a[0][1]) for a, b in zip(run, run[1:])]
    ks = []
    for g in gaps:
        p = srclib.phi(g)
        ks.append((p - 10) // 14 if p % 14 == 10 else None)
    return run, gaps, ks


def least_period(seq, maxm=24, need=2):
    for m in range(1, maxm + 1):
        if len(seq) >= need * m + m and all(seq[t] == seq[t + m] for t in range(len(seq) - m)):
            return m
    return None


def necklace(word):
    m = len(word)
    return min(tuple(word[i:] + word[:i]) for i in range(m))


def closed_walk(word):
    m = len(word)
    return all((word[i], word[(i + 1) % m]) in G_PAIRS for i in range(m))


def rand_junk(seed, J):
    rnd = random.Random(seed)
    return ''.join(rnd.choice('01') for _ in range(J))


def objects(ids):
    """Compact view: (name, x) for everything, merging runs of stream
    objects and single A's into counts."""
    out = []
    for nm, v, ab in ids:
        key = 'S' if is_stream(nm) else nm
        if out and out[-1][0] == key and key in ('S', 'A'):
            out[-1] = (key, out[-1][1], out[-1][2] + 1)
        else:
            out.append((key, ab[0], 1))
    return out
