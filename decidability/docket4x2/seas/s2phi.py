#!/usr/bin/env python3
"""S2's right-frontier map. A at the right frontier, tape J (01)^(k+1) [A] (tape order). Run to the next A visit at the
right frontier; strip the maximal (01)+ suffix to get J'. Reports J' or halt / cycler (B or C at the right frontier) /
clean (J' blank) / fuel."""
import sys, itertools
from sim import parse
T = parse('1LB---_0RC0LD_1RB1RA_0LB0LC')
def strip(t):
    # t: list in tape order ending with the mark 1; strip trailing (01) blocks
    m = 0
    while len(t) >= 2 and t[-2:] == [0, 1]: t = t[:-2]; m += 1
    while t and t[0] == 0: t = t[1:]
    return t, m
def phi(J, k=3, cap=200000):
    tape = {}
    w = J + [0, 1] * (k + 1)
    for i, x in enumerate(w): tape[i] = x
    pos = len(w); q = 0
    for t in range(cap):
        s = tape.get(pos, 0)
        if t > 0 and s == 0:
            nz = [i for i, v in tape.items() if v]
            if not nz: return ('blank',)
            if pos > max(nz):
                if q in (1, 2): return ('cycler', t)
                if q == 0:
                    lo = min(nz)
                    tt = [tape.get(i, 0) for i in range(lo, pos)]
                    J2, m = strip(tt)
                    return ('ok', J2, m, t)
        a = T[(q, s)]
        if a is None: return ('halt', t + 1)
        tape[pos] = a[0]; pos += a[1]; q = a[2]
    return ('fuel',)
if __name__ == '__main__':
    N = int(sys.argv[1])
    bad = 0
    for n in range(1, N + 1):
        for bits in itertools.product([0, 1], repeat=n):
            J = list(bits)
            if J[0] != 1: continue
            if len(J) >= 2 and J[-2:] == [0, 1]: continue
            r = phi(J, 3); r2 = phi(J, 6)
            same = (r[0] == r2[0]) and (r[0] != 'ok' or r[1] == r2[1])
            if r[0] == 'ok':
                J2 = r[1]
                ok = len(J2) < len(J)
                if not ok: bad += 1
                if len(sys.argv) > 2 or not ok:
                    print(''.join(map(str, J)), '->', ''.join(map(str, J2)) or '-', 'm=%d' % r[2], '' if same else 'DEPENDS', '' if ok else 'NOT SHORTER')
            else:
                if len(sys.argv) > 2: print(''.join(map(str, J)), '->', r[0], '' if same else 'DEPENDS')
    print('bad', bad)
