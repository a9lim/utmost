#!/usr/bin/env python3
"""slowest.py SPEC SPAN [STEPS] [K]: the K slowest halting starts of a span
(default 3), and how many starts do not halt within STEPS (default 20000)."""
import sys

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import tm

spec, span = sys.argv[1], int(sys.argv[2])
cap = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
k = int(sys.argv[4]) if len(sys.argv) > 4 else 3
T = tm.parse(spec)
best, open_ = [], 0
for cfg in tm.starts(len(spec.split('_')), span):
    h = tm.halts(T, cfg, cap)
    if h is None:
        open_ += 1
    else:
        best.append((h, tm.fmt(*cfg)))
best.sort(reverse=True)
for h, c in best[:k]:
    print(h, c)
print('not halted within %d: %d' % (cap, open_))
