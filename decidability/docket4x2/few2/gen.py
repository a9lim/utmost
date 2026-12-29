#!/usr/bin/env python3
"""gen.py KIND ARGS > table : side automata tables "n0 n1" per state, state 0 = blank.
  win J            window of the J nearest cells + flag for a 1 beyond
  runs R K P       last R runs (symbol, length exact < K, else K + (len-K) mod P), flag for runs beyond
  prod A B         product of two table files (pairs reachable from (0,0))
Prints the table and, to stderr, the state count. State names to FILE.names if NAMES env set."""
import sys
def bfs(start, step):
    idx = {start: 0}; order = [start]; tab = []
    i = 0
    while i < len(order):
        s = order[i]; row = []
        for x in (0, 1):
            t = step(s, x)
            if t not in idx: idx[t] = len(order); order.append(t)
            row.append(idx[t])
        tab.append(row); i += 1
    return tab, order
kind = sys.argv[1]
if kind == 'win':
    J = int(sys.argv[2])
    def step(s, x):
        w, f = s
        if w == () and not f and x == 0: return s
        nw = (w + (x,))[-J:] if True else None
        # w is the full window tuple of length J once nonblank
        full = ((0,) * J + w + (x,))[-J:]
        oldfar = ((0,) * J + w)[-J] if len(w) else 0
        return (full, f or bool(((0,) * J + w)[-J]))
    tab, order = bfs(((), False), step)
elif kind == 'runs':
    R, K, P = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    def inc(l): return l + 1 if l + 1 < K + P else K + ((l + 1 - K) % P)
    def step(s, x):
        runs, f = s
        if not runs:
            if x == 0: return s
            return (((1, 1),), False)
        sym, l = runs[-1]
        if x == sym: return (runs[:-1] + ((sym, inc(l)),), f)
        nr = runs + ((x, 1),)
        if len(nr) > R: return (nr[1:], True)
        return (nr, f)
    tab, order = bfs(((), False), step)
elif kind == 'pw':
    P, J = int(sys.argv[2]), int(sys.argv[3])
    # ('e', word) exact from the first 1 (len <= P+J); ('g', prefix, window) with a gap
    def step(s, x):
        if s == ('e', ()) and x == 0: return s
        if s[0] == 'e':
            w = s[1] + (x,)
            if len(w) <= P + J: return ('e', w)
            return ('g', w[:P], w[-J:])
        return ('g', s[1], (s[2] + (x,))[-J:])
    tab, order = bfs(('e', ()), step)
elif kind == 'prod':
    A = [list(map(int, l.split())) for l in open(sys.argv[2]) if l.strip()]
    B = [list(map(int, l.split())) for l in open(sys.argv[3]) if l.strip()]
    tab, order = bfs((0, 0), lambda s, x: (A[s[0]][x], B[s[1]][x]))
for r in tab: print(r[0], r[1])
import os
if os.environ.get('NAMES'):
    with open(os.environ['NAMES'], 'w') as f:
        for s in order: f.write(repr(s) + '\n')
print(len(tab), file=sys.stderr)
