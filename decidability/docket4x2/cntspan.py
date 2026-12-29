#!/usr/bin/env python3
"""cntspan.py SPEC...: for random words of 8, 16, 24 cells (300 each, a random state and cell), how
many runs do not halt in 3,000,000 steps and how far the others go left and right of their input
(../targets/4x2-counters.md section 3)."""
import random, sys
def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(2):
            a = row[3*s:3*s+3]
            T[q, s] = None if a[0] in '-' else (int(a[0]), 1 if a[1] == 'R' else -1, ord(a[2]) - 65)
    return T
def run(T, tape, pos, q, lo, hi, S):
    mn, mx = pos, pos
    for t in range(S):
        a = T[q, tape.get(pos, 0)]
        if a is None:
            return t, lo - mn, mx - hi
        w, d, q = a
        tape[pos] = w; pos += d
        mn = min(mn, pos); mx = max(mx, pos)
    return None, lo - mn, mx - hi
for spec in sys.argv[1:]:
    T = parse(spec); random.seed(1); worst = {}
    for L in (8, 16, 24):
        out = (0, 0); open_ = 0
        for _ in range(300):
            tape = {i: random.randint(0, 1) for i in range(L)}
            t, l, r = run(T, tape, random.randrange(L), random.randrange(4), 0, L - 1, 3000000)
            if t is None: open_ += 1
            out = (max(out[0], l), max(out[1], r))
        worst[L] = (out, open_)
    print(spec, worst)
