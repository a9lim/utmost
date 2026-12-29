"""Rule 110's periodic backgrounds: attractor cycles on rings of size p.
Prints, for each cycle up to rotation, a representative row, its temporal
period and drift. Usage: python backgrounds.py PMAX"""
import sys
import numpy as np


def ring_step(x, p):
    m = (1 << p) - 1
    l = ((x << 1) | (x >> (p - 1))) & m   # left neighbour of bit b is bit b+1 -> x >> 1 rotated
    left = ((x >> 1) | (x << (p - 1))) & m
    right = ((x << 1) | (x >> (p - 1))) & m
    return ((x ^ right) | (x & ~left)) & m


def rot(x, k, p):
    m = (1 << p) - 1
    k %= p
    return ((x << k) | (x >> (p - k))) & m if k else x


def cycles(p):
    N = 1 << p
    xs = np.arange(N, dtype=np.uint64)
    f = ring_step(xs, p).astype(np.int64)
    # land in cycles: apply f N times by pointer doubling
    g = f.copy()
    for _ in range(p + 2):
        g = g[g]
    oncycle = np.unique(g)
    seen = set()
    out = []
    for s in oncycle.tolist():
        if s in seen:
            continue
        cyc = [s]
        y = int(f[s])
        while y != s:
            cyc.append(y)
            y = int(f[y])
        # canonical up to rotation
        allrots = {rot(c, k, p) for c in cyc for k in range(p)}
        seen |= allrots
        # minimal spatial period
        sp = next(d for d in range(1, p + 1) if p % d == 0 and rot(s, d, p) == s)
        if sp < p:
            continue
        # temporal period up to shift: smallest T with f^T(s) = rot(s, k)
        y, T = s, 0
        while True:
            y = int(f[y]); T += 1
            k = next((k for k in range(p) if rot(s, k, p) == y), None)
            if k is not None:
                break
        out.append((format(s, '0%db' % p), len(cyc), T, k))
    return out


if __name__ == '__main__':
    for p in range(1, int(sys.argv[1]) + 1):
        for row, L, T, k in cycles(p):
            print(f"p={p:2d} row {row} cycle {L} period {T} shift {k}")
