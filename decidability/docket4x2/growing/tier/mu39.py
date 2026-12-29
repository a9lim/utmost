#!/usr/bin/env python3
"""mu39.py N: #39's hand measure on lists (trailing blanks kept, as the Lean tape keeps them).

psi(W) on the free word W of B:[0]010 W (lists): psi(1 0 R) = 0 1 R, psi([1]) = [0, 1],
psi(1 1 ..) = halt, psi(0 1^a 0 R) = 1 0^(a+1) psi(R), off the end = closed. Next visit word
Phi(W) = 0 psi(W). strip drops leading 010s. mu(W) = 2 |strip W| + b(strip W), b by the first
cells: 1.. 5, 001.. 0, 000.. / 00 / 0 / [] 4, 011.. 3, [0,1] 1 (shifted by 3 to stay natural).
Checks mu(Phi W) < mu(W) on every list of up to N cells, and Phi against simulation to N0 cells."""
import sys, os
from itertools import product

def psi(W):
    if not W: return None
    if W[0] == 1:
        if len(W) == 1: return [0, 1]
        if W[1] == 1: return None
        return [0, 1] + W[2:]
    a = 0; i = 1
    while i < len(W) and W[i] == 1: a += 1; i += 1
    if i >= len(W): return None
    r = psi(W[i+1:])
    return None if r is None else [1] + [0] * (a + 1) + r

def strip(W):
    while W[:3] == [0, 1, 0]: W = W[3:]
    return W

def b(Z):
    if Z[:1] == [1]: return 5
    if Z[:3] == [0, 0, 1]: return 0
    if Z == [0, 1]: return 1
    if Z[:3] == [0, 1, 1]: return 3
    if Z[:2] == [0, 1]: return 99  # 010.. never stripped
    return 4

def mu(W):
    Z = strip(W)
    return 2 * len(Z) + b(Z)

if __name__ == '__main__':
    N = int(sys.argv[1]); N0 = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    bad = 0; cnt = 0
    for n in range(N + 1):
        for ws in product((0, 1), repeat=n):
            W = list(ws)
            r = psi(W)
            if r is None: continue
            cnt += 1
            if mu([0] + r) >= mu(W):
                bad += 1
                if bad < 10: print('rise', W, [0] + r, mu(W), mu([0] + r))
    print('lists <=', N, 'transitions', cnt, 'rises', bad)
    if N0:
        from vcheck import M, run, start, fmap, HERE
        m, p, u, wt = M['39']
        tm = fmap.parse(m); pat = fmap.Pat(p)
        closed = [fmap.Pat(l.strip()) for l in open(os.path.join(HERE, m + '.closed')) if l.strip()]
        mism = 0
        for n in range(N0 + 1):
            for ws in product('01', repeat=n):
                tape, pos = start(pat, ''.join(ws))
                e, vis = run(tm, pat, closed, 1, tape, pos, 200000)
                r = psi([int(c) for c in ws])
                sim = vis[1][4:] if len(vis) > 1 else None
                mine = None if r is None else ''.join(map(str, [0] + r)).rstrip('0')
                if sim != mine:
                    mism += 1
                    if mism < 5: print('mismatch', ws, sim, mine)
        print('simulation to', N0, 'mismatches', mism)
