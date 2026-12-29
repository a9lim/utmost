"""Replay a junkwall.c line in Python: python replay.py PH CELLS T
(PH = phase of the ether cell next to the junk, as junkwall prints it)."""
import sys
from collections import Counter
from gliders import ether_word
from r110 import step
from classify import gliders
ph, u, T = int(sys.argv[1]), sys.argv[2], int(sys.argv[3])
lead = int(1.4 * T) + 100
row = ether_word((ph - lead + 1) % 14, lead) + u
n = len(row); x = int(row, 2); m = (1 << (n + 4)) - 1
hist = []
for t in range(T):
    x = step(x, m)
    if t >= T - 2000:
        hist.append(x & ((1 << 512) - 1))
per = next((p for p in range(1, 1000) if all(hist[-1 - i] == hist[-1 - i - p] for i in range(p))), None)
g = gliders(x, 0, n - int(0.7 * T) - 100)
print('window period', per, 'gliders', dict(Counter(nm[0] for d, nm, w in g)))
print([(d, nm[0]) for d, nm, w in g][-12:])
