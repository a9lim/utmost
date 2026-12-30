#!/usr/bin/env python3
"""climb.py H Z SECONDS: hill-climb run-length vectors with Z zeros (no 00) for the largest
overshoot past the word's end, over every entry state; prints improvements."""
import sys, random, time
from fx import *
h, Z, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
T = machine(h)
def word(runs):
    w = []
    for i, r in enumerate(runs):
        if i: w.append(0)
        w += [1] * r
    return tuple(w)
def score(runs):
    w = word(runs); best = (-1, None)
    for q in entries(T):
        r = exc(T, q, w, N=2 * 10 ** 6, info=True)
        if r[0] == 'long': return (999, q)
        best = max(best, (r[4] - len(w), q))
    return best
random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 0)
t0 = time.time(); best = -1
while time.time() - t0 < secs:
    runs = [random.randint(0, 3)] + [random.randint(1, 12) for _ in range(Z)]
    s = score(runs)
    for it in range(200):
        r2 = list(runs); i = random.randrange(len(r2))
        r2[i] = max(0 if i == 0 else 1, r2[i] + random.choice((-3, -2, -1, 1, 2, 3)))
        if sum(r2) > 120: continue
        s2 = score(r2)
        if s2[0] >= s[0]: runs, s = r2, s2
    if s[0] > best:
        best = s[0]; print(best, Q(s[1]), runs, len(word(runs)), flush=True)
