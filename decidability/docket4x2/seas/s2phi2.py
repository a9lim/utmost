#!/usr/bin/env python3
"""For every left word u (tape order) of length <= N, run S2 from u [A] (blank right) to the next A visit at the right
frontier; J(u) = u without its maximal (01)* suffix and leading zeros. Check |J(u')| < |J(u)| (J = '1' counts as empty)."""
import sys, itertools
from sim import parse
from s2phi import strip
T = parse('1LB---_0RC0LD_1RB1RA_0LB0LC')
def J(t):
    j, m = strip(list(t))
    return j
def size(j): return 0 if j in ([], [1]) else len(j)
def nextA(u, cap=500000):
    tape = {i: x for i, x in enumerate(u)}
    pos = len(u); q = 0
    for t in range(cap):
        s = tape.get(pos, 0)
        if t > 0 and s == 0:
            nz = [i for i, v in tape.items() if v]
            if nz and pos > max(nz):
                if q in (1, 2): return ('cycler', t)
                if q == 0:
                    return ('ok', [tape.get(i, 0) for i in range(min(nz), pos)], t)
            if not nz and q in (1, 2): return ('cycler', t)
        a = T[(q, s)]
        if a is None: return ('halt', t + 1)
        tape[pos] = a[0]; pos += a[1]; q = a[2]
    return ('fuel',)
if __name__ == '__main__':
    N = int(sys.argv[1]); verbose = len(sys.argv) > 2
    from collections import Counter
    c = Counter(); worst = 0
    for n in range(0, N + 1):
        for bits in itertools.product([0, 1], repeat=n):
            u = list(bits)
            if u and u[0] == 0: continue
            r = nextA(u)
            if r[0] == 'ok':
                j0, j1 = J(u), J(r[1])
                worst = max(worst, r[2])
                if size(j0) == 0:
                    c['clean->ok' if size(j1) == 0 else 'clean->dirty'] += 1
                    if size(j1) != 0 or verbose: print('CLEAN', ''.join(map(str, u)), '->', ''.join(map(str, r[1])))
                elif size(j1) < size(j0): c['shorter'] += 1
                else:
                    c['NOT'] += 1; print('NOT', ''.join(map(str, u)), '->', ''.join(map(str, r[1])), size(j0), size(j1))
            else: c[r[0]] += 1
    print(c, 'max steps', worst)
