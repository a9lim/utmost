# the language of the tape from cell f0+OFF on (f0 = input's far end), at every call start,
# over every word to N cells; also which kinds of calls start at or past f0+OFF
import sys
from collections import Counter
from m2tape import Tape, Esc
from m2tab import words
sys.setrecursionlimit(100000)
def F(T, q, kind, f0, OFF, seen, starts):
    f = T.far()
    seen[''.join('1' if T.g(i) else '.' for i in range(f0 + OFF, f + 1))] += 1
    if q >= f0 + OFF:
        starts[(kind, q - f0, ''.join('1' if T.g(i) else '.' for i in range(f0 + OFF, f + 1)))] += 1
    g, s = T.g, T.s
    if q > f: raise Esc
    if g(q) == 1:
        if g(q+1) == 0:
            s(q-2,1); s(q-1,0); s(q,0); s(q+1,1); return 'A'
        s(q-2,1); s(q-1,0); s(q,0); s(q+1,0); return 'A'
    k = 0
    while g(q+1+k) == 1: k += 1
    if k >= 1:
        if q+1+k > f: raise Esc
        F(T, q+2+k, 'tok', f0, OFF, seen, starts)
        s(q-2,1); s(q-1,0)
        for j in range(k): s(q+j,0)
        return 'A'
    r = F(T, q+2, 'zz', f0, OFF, seen, starts)
    if r == 'D':
        s(q-2,1); s(q-1,0); return 'A'
    F(T, q+2, 'nest', f0, OFF, seen, starts)
    s(q-2,0); s(q-1,0); return 'D'
if __name__ == '__main__':
    N = int(sys.argv[1]); OFF = int(sys.argv[2])
    seen = Counter(); starts = Counter()
    for n in range(1, N+1):
        for x in words(n):
            T = Tape(x); f0 = T.far()
            try: F(T, 0, 'top', f0, OFF, seen, starts)
            except Esc: pass
    print('tails from f0%+d:' % OFF, len(seen))
    for k, v in sorted(seen.items(), key=lambda t: (len(t[0]), t[0])): print('  %-14s %d' % (k, v))
    print('calls starting at >= f0%+d:' % OFF)
    for k, v in sorted(starts.items(), key=lambda t: (t[0][1], t[0][0], t[0][2])): print('  ', k, v)
