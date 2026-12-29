"""Print one period of a left visit's glider: the tape from the last 1 behind the front to the
front, with the head, at each step of one period, after the visit has gone 400 cells deep.
usage: glider.py SPEC Q WORD(near first)"""
import sys
from lexprobe import table
spec, q, w = sys.argv[1], 'ABCD'.index(sys.argv[2]), [int(c) for c in sys.argv[3]]
T = table(spec, 'L'); t = w + [0] * 2000; p = 0; deep = 0; start = None; lines = []
for s in range(10 ** 6):
    if deep > len(w) + 400 and start is None: start = deep
    if start is not None:
        lo = max(0, deep - 16); hi = deep + 3
        row = ''.join(('[%d%s]' % (t[i], 'ABCD'[q])) if i == p else str(t[i]) for i in range(lo, hi))
        lines.append('%6d d=%d %s' % (s, deep, row))
        if deep >= start + 2 and p == deep and len(lines) > 3: break
    a = T[(q, t[p])]
    if a is None: print('halt'); break
    x, d, q = a; t[p] = x; p += d
    deep = max(deep, p)
print('\n'.join(lines[:200]))
print('behind the window, cells', max(0, deep - 60), 'to', deep - 16, ':', ''.join(map(str, t[max(0, deep - 60):deep - 16])))
