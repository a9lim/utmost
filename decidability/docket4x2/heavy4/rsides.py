#!/usr/bin/env python3
"""rsides.py LSPEC RSPEC OUT: run-length side automata for a wall machine (symbols 0, 1, wall 2)
for UTMOST_RANK_SIDES (heavy4). SPEC as runsides.py's, 0=K.P,1=K.P: the run in progress, its
symbol and length exact up to K, then mod P. Left: the wall is a sink. Right: reads the wall
first (far end), then the region; a separate copy of the run states after the wall."""
import sys
def auto(spec, wall_flag):
    KP = {}
    for part in spec.split(','):
        s, kp = part.split('='); k, p = kp.split('.'); KP[int(s)] = (int(k), int(p))
    def first(s): return 1 if KP[s][0] >= 1 else ('t', 0)
    def nxt(s, c):
        K, P = KP[s]
        if isinstance(c, int): return c + 1 if c < K else ('t', 0)
        return ('t', (c[1] + 1) % P)
    flags = (False, True) if wall_flag else (False,)
    st = [None]; 
    for f in flags:
        if f: st.append(('W',))
        for s in (0, 1):
            K, P = KP[s]
            for c in list(range(1, K + 1)) + [('t', i) for i in range(P)]:
                st.append((f, s, c))
    st.append('SINK')
    idx = {x: i for i, x in enumerate(st)}
    d = []
    for x in st:
        for y in (0, 1, 2):
            if x == 'SINK': t = 'SINK'
            elif x is None:
                if y == 0: t = None
                elif y == 1: t = (False, 1, first(1))
                else: t = ('W',) if wall_flag else 'SINK'
            elif x == ('W',):
                t = (True, y, first(y)) if y < 2 else 'SINK'
            else:
                f, s, c = x
                if y == 2: t = 'SINK'
                elif y == s: t = (f, s, nxt(s, c))
                else: t = (f, y, first(y))
            if t is not None and t != 'SINK' and t != ('W',) and t[0] is False and t[1] == 0 and x is None:
                t = None
            d.append(idx[t])
    return len(st), d
kl, dl = auto(sys.argv[1], False)
kr, dr = auto(sys.argv[2], True)
open(sys.argv[3], 'w').write('%d\t%d\t%s\t%s\n' % (kl, kr, ','.join(map(str, dl)), ','.join(map(str, dr))))
print(kl, kr)
