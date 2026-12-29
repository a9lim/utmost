#!/usr/bin/env python3
"""S3's right-frontier map at C: tape u [C] (u nearest first, blank right). Next C visit at the right frontier.
Words shown with the prefix 1^4 0 (110)^j stripped: 'R<j>|rest'."""
import sys, itertools, random
from sim import parse
T = parse('---1LB_1RC1LC_0LA1RD_1RB0RB')
def nextC(u, cap=200000):
    tape = {-(i + 1): x for i, x in enumerate(u)}
    pos = 0; q = 2
    lo = -len(u)
    for t in range(cap):
        s = tape.get(pos, 0)
        if t > 0 and s == 0 and q == 2:
            nz = [i for i, v in tape.items() if v]
            if not nz or pos > max(nz):
                l2 = min(nz) if nz else pos
                return ('ok', [tape.get(pos - 1 - i, 0) for i in range(pos - l2)], pos, t)
        a = T[(q, s)]
        if a is None: return ('halt', t + 1)
        if pos < lo - 60: return ('escapeL', t)
        tape[pos] = a[0]; pos += a[1]; q = a[2]
    return ('fuel',)
def show(w):
    w = list(w)
    j = None
    if w[:5] == [1, 1, 1, 1, 0]:
        j = 0; r = w[5:]
        while r[:3] == [1, 1, 0]: j += 1; r = r[3:]
        return 'R%d|%s' % (j, ''.join(map(str, r)))
    return '?|' + ''.join(map(str, w))
if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'seq':
        u = [int(c) for c in sys.argv[2]]
        for _ in range(int(sys.argv[3])):
            r = nextC(u)
            if r[0] != 'ok': print(r); break
            print('%6d shift %3d  %s' % (r[3], r[2], show(r[1]))); u = r[1]
    elif mode == 'junk':
        j = int(sys.argv[2]); N = int(sys.argv[3])
        R = [1, 1, 1, 1, 0] + [1, 1, 0] * j
        for n in range(0, N + 1):
            for bits in itertools.product([0, 1], repeat=n):
                g = list(bits)
                if g and g[-1] == 0: continue
                r = nextC(R + g)
                print(''.join(map(str, g)) or '-', '->', show(r[1]) if r[0] == 'ok' else r[0], 'shift %d' % r[2] if r[0] == 'ok' else '')
