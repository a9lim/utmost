#!/usr/bin/env python3
"""p29swaps.py: #29's pointer system, the track phases between P3 events: per excursion over
no-00 words up to N cells, the number of P3 events (track swaps), and at each swap the 1s on
B's track and off it (heavy4)."""
import sys
sys.path.insert(0, '.')
from probe import words
def run(w, st, verbose=False):
    f = {i + 1: c for i, c in enumerate(w)}; g = lambda i: f.get(i, 0)
    if st == 'B': y = 1
    elif st == 'A':
        if g(1) == 0: return 'halt', []
        f[1] = 0; y = 2
    else:
        if g(1) == 0: f[1] = 1; y = 2
        else:
            f[1] = 0
            if g(2) == 0: return 'halt', []
            f[2] = 0; y = 3
    sw = []
    while True:
        if y <= 0: return 'exit', sw
        if g(y) == 0: f[y] = 1; y -= 2
        elif g(y + 1) == 0: f[y], f[y + 1] = 0, 1; y += 2
        elif g(y + 2) == 1:
            NB = sum(v for k, v in f.items() if (k - y) % 2 == 0); NO = sum(f.values()) - NB
            sw.append((y, NB, NO)); f[y] = f[y + 1] = f[y + 2] = 0; y += 3
        else: return 'halt', sw
N = int(sys.argv[1]); mx = {}
for w in words(N):
    for st in 'ABD':
        k, sw = run(w, st)
        mx[len(w)] = max(mx.get(len(w), 0), len(sw))
print('max swaps by length', mx)
for w in ['0101110110111', '1111111111111111', '1011011011011011']:
    for st in 'ABD':
        k, sw = run(tuple(int(c) for c in w), st)
        print(st, w, k, sw)
