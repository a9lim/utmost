#!/usr/bin/env python3
"""sim.py MACHINE STATE LEFTWORD(tape order) [RIGHTWORD] [-t] -- run, print tape at every turn (-t) or every visit."""
import sys
def parse(m):
    tm = {}
    for q, p in enumerate(m.split('_')):
        for x in range(2):
            t = p[3*x:3*x+3]
            tm[q, x] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm
def show(t, p, q, lo, hi):
    s = ''
    for i in range(lo, hi+1):
        c = str(t.get(i, 0))
        s += ('[%s%s]' % ('ABCD'[q], c)) if i == p else c
    return s
def run(m, q, left, right='', steps=100000, turns=True, cb=None):
    tm = parse(m)
    t = {}
    for i, c in enumerate(reversed(left)):
        t[-1-i] = int(c)
    for i, c in enumerate(right):
        t[1+i] = int(c)
    t[0] = 0
    p = 0
    lastd = None
    out = []
    for s in range(steps):
        tr = tm[q, t.get(p, 0)]
        if tr is None:
            return 'halt', s, out
        w, d, q2 = tr
        if cb: cb(s, t, p, q)
        if turns and d != lastd:
            out.append((s, show(t, p, q, min(t)-1, max(t)+1)))
        lastd = d
        t[p] = w; p += d; q = q2
    return 'run', steps, out
if __name__ == '__main__':
    m, q, left = sys.argv[1], ord(sys.argv[2]) - 65, sys.argv[3]
    right = sys.argv[4] if len(sys.argv) > 4 and not sys.argv[4].startswith('-') else ''
    r, s, out = run(m, q, left, right)
    for x in out: print('%5d %s' % x)
    print(r, s)
