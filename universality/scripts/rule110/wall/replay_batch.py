"""Replay junkwall.c's non-quiet, non-Cook lines in Python with a long lead
of ether (no forced boundary) and report what is next to the wall.
Usage: python replay_batch.py T FILES..."""
import sys
from collections import Counter
from gliders import ether_word
from r110 import step
from classify import gliders
T = int(sys.argv[1])
for fn in sys.argv[2:]:
    for line in open(fn):
        f = line.split()
        if len(f) > 5 and f[5] == 'cook':
            continue
        sd, J, ph, per, u = f[:5]
        ph = int(ph)
        lead = int(1.4 * T) + 100
        row = ether_word((ph - lead + 1) % 14, lead) + u
        n = len(row); x = int(row, 2); m = (1 << (n + 4)) - 1
        hist = []
        for t in range(T):
            x = step(x, m)
            if t >= T - 3000:
                hist.append(x & ((1 << 512) - 1))
        p = next((q for q in range(1, 1500) if all(hist[-1 - i] == hist[-1 - i - q] for i in range(q))), None)
        g = gliders(x, 0, n - int(0.7 * T) - 100)
        near = [(d, nm[0]) for d, nm, w in g if d < 1200]
        print(sd, J, 'period', p, 'near wall', near[-8:], 'all', dict(Counter(nm[0] for d, nm, w in g)), flush=True)
