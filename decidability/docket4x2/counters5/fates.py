#!/usr/bin/env python3
"""Fates of T15 from random short configurations: steps to halt or to the closed set.

    fates.py PARTIAL [--n N] [--maxw W] [--fuel F]
"""
import argparse, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..')); sys.path.insert(0, HERE)
import lplevels as LPL, realtr as RT


def inA(c, q, tape, pos):
    nz = [i for i, v in enumerate(tape) if v]
    if nz:
        lo, hi = min(nz[0], pos), max(nz[-1], pos)
    else:
        lo = hi = pos
    left = [tape[i] for i in range(pos - 1, lo - 1, -1)]
    right = [tape[i] for i in range(pos + 1, hi + 1)]
    a = RT.classL(c, left); b = RT.classR(c, right)
    return c.nonhalt[c.cls(a, q, tape[pos], b)]


def run(c, q, cells, p, fuel, every=256):
    N = len(cells) + 2 * fuel // every + 4000
    off = N // 2
    tape = bytearray(2 * N)
    for i, v in enumerate(cells):
        tape[off + i] = v
    pos = off + p
    T = c.T
    for k in range(fuel):
        if k % every == 0 and inA(c, q, tape, pos):
            return 'A', k
        act = T[(q, tape[pos])]
        if act is None:
            return 'halt', k
        w, mv, q2 = act
        tape[pos] = w
        pos += 1 if mv else -1
        q = q2
        if pos <= 0 or pos >= len(tape) - 1:
            return 'edge', k
    return 'fuel', fuel


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('partial'); ap.add_argument('--n', type=int, default=300)
    ap.add_argument('--maxw', type=int, default=16); ap.add_argument('--fuel', type=int, default=200000)
    ap.add_argument('--seed', type=int, default=3)
    a = ap.parse_args()
    c = LPL.Cert(open(a.partial).read().strip('\n').split('\n')[-1])
    rng = random.Random(a.seed)
    out = []
    for i in range(a.n):
        w = rng.randint(2, a.maxw)
        cells = [rng.randint(0, 1) for _ in range(w)]
        p = rng.randrange(w); q = rng.randrange(4)
        fate, k = run(c, q, cells, p, a.fuel)
        out.append((k, fate, q, cells, p))
    out.sort(key=lambda x: -x[0])
    from collections import Counter
    print(Counter(x[1] for x in out))
    for k, fate, q, cells, p in out[:15]:
        print(k, fate, RT.show(q, list(reversed(cells[:p])), cells[p], cells[p + 1:]))


if __name__ == '__main__':
    main()
