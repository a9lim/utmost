"""E6 (row ends 1^6) vs eventD on longer batteries: A trains of 1..8 at every
phase and spacing (as d63grid), D behind 1..4 A's, and the quiet rows.
Reports, per kind, how many rows ever show E6 / eventD within T steps, and
whether the first eventD is always the first E6 + 2."""
import sys
sys.path[:0] = ['../wall', '../engine']
from lib import compose, SPEC
from d63fast import step, E_at
from detsearch import make_quiet
from collections import Counter
def firsts(x, T):
    f6 = fe = f3 = None
    for t in range(T):
        y = step(x)
        if f6 is None and x & 63 == 63: f6 = t
        if f3 is None and x & 31 == 3: f3 = t
        if fe is None and E_at(x, y): fe = t
        if fe is not None and f6 is not None and f3 is not None: break
        x = y
    return f6, f3, fe
c = Counter()
eth = ('ether', 0, 1400)
for k in range(1, 9):
    for j in range(3):
        for g in (0, 3, 7, 13):
            row = compose([eth] + [('g', 'A', j, g)] * k + [('wall', 3, 20)]).lstrip('0')
            f6, f3, fe = firsts(int(row, 2), 2000)
            c[('A train', f6 is not None, fe is not None)] += 1
for k in range(1, 5):
    for nm in ('D1', 'D2'):
        for j in range(0, SPEC[nm][0], 3):
            row = compose([eth, ('g', nm, j, 0)] + [('g', 'A', 0, 5)] * k + [('wall', 3, 20)]).lstrip('0')
            f6, f3, fe = firsts(int(row, 2), 2000)
            c[('D behind A', f6 is not None, fe is not None, fe == f3 and f6 is not None and fe == f6 + 2)] += 1
for w in make_quiet(60, 120, 5):
    f6, f3, fe = firsts(int(w, 2), 120)
    c[('quiet', f6 is not None, fe is not None)] += 1
for k, v in sorted(c.items()): print(k, v)
