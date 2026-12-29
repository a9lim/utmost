"""Transparent garbage in the normalizing systems (reversible.md section 2).

A garbage family F for a program ks and a set E of read shifts is a set of
words of length m*P such that every word of F, read at any shift e in E
(bit j at run ks[(e + j) % P]):
  - does not halt,
  - emits a word whose length is a multiple of m*P (so it passes the carry,
    the output position mod P, unchanged), and
  - whose emission, cut at multiples of m*P, is a list of words of F.
`gfp` computes the largest such F (the greatest fixed point).

    python3 garbage.py scan NAME PMAX KMAX [m]   # every program, every E = {0, d}
    python3 garbage.py show NAME ks d [m]
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '7x3var'))
from systems import HALT, emit  # noqa: E402

ECACHE = {}


def em(name, b, k):
    key = (name, b, k)
    if key not in ECACHE:
        e = emit(name, b, k)
        ECACHE[key] = None if e == HALT else tuple(e)
    return ECACHE[key]


def emission(name, word, ks, e):
    P = len(ks)
    out = []
    for j, b in enumerate(word):
        x = em(name, b, ks[(e + j) % P])
        if x is None:
            return None
        out.extend(x)
    return tuple(out)


def gfp(name, ks, E, m=1):
    P = len(ks)
    L = m * P
    cand = {}
    for w in itertools.product((0, 1), repeat=L):
        ems = []
        ok = True
        for e in E:
            x = emission(name, w, ks, e)
            if x is None or len(x) % L:
                ok = False
                break
            ems.append(x)
        if ok:
            cand[w] = ems
    F = set(cand)
    while True:
        drop = set()
        for w in F:
            for x in cand[w]:
                if any(x[i:i + L] not in F for i in range(0, len(x), L)):
                    drop.add(w)
                    break
        if not drop:
            return F, cand
        F -= drop


def canonical(ks):
    """Least rotation, to skip programs equal up to rotation."""
    P = len(ks)
    return min(tuple(ks[i:] + ks[:i]) for i in range(P))


THRESH = {'N1': (3, 2), 'N0': (2, 1), 'M0': (1, 1), 'M1': (1, 1)}


def scan(name, pmax, kmax, m=1):
    c, d = THRESH[name]
    found = []
    for P in range(2, pmax + 1):
        seen = set()
        n_prog = 0
        for ks in itertools.product(range(kmax + 1), repeat=P):
            ks = list(ks)
            if 0 not in ks or c * sum(ks) <= d * P:
                continue
            cks = canonical(ks)
            if cks in seen:
                continue
            seen.add(cks)
            n_prog += 1
            for dd in range(1, P):
                F, _ = gfp(name, ks, (0, dd), m)
                if F:
                    found.append((tuple(ks), dd, len(F)))
        print(name, 'P', P, 'programs', n_prog, 'with garbage so far', len(found), flush=True)
    return found


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'scan':
        name, pmax, kmax = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
        m = int(sys.argv[5]) if len(sys.argv) > 5 else 1
        for f in scan(name, pmax, kmax, m)[:40]:
            print(f)
    elif cmd == 'show':
        name = sys.argv[2]
        ks = [int(x) for x in sys.argv[3].split(',')]
        dd = int(sys.argv[4])
        m = int(sys.argv[5]) if len(sys.argv) > 5 else 1
        F, cand = gfp(name, ks, (0, dd), m)
        for w in sorted(F):
            print(''.join(map(str, w)), [''.join(map(str, x)) for x in cand[w]])
