"""Look at one junk seed next to the wall over a long run.
Usage: python gunlook.py CELLS T [phase]"""
import sys
from gliders import ether_word
from r110 import step, bits
from classify import wall_bit, gliders
u, T = sys.argv[1], int(sys.argv[2])
ph = int(sys.argv[3]) if len(sys.argv) > 3 else 0
lead = int(1.4 * T) + 100
for ph in ([ph] if len(sys.argv) > 3 else range(14)):
    row = ether_word(ph, lead) + u
    n = len(row); x = int(row, 2); m = (1 << (n + 4)) - 1
    hist = []
    for t in range(T):
        x = step(x, m)
        if t >= T - 2000:
            hist.append(x & ((1 << 300) - 1))
    per = next((p for p in range(1, 1000) if all(hist[-1 - i] == hist[-1 - i - p] for i in range(p))), None)
    g = gliders(x, 0, n - int(0.7 * T) - 100)
    from collections import Counter
    c = Counter('/'.join(nm) for d, nm, w in g)
    print(f"phase {ph:2d}: wall window period {per}; gliders left of wall: {len(g)} {dict(c)}")
    if len(sys.argv) > 3:
        print([(d, '/'.join(nm)) for d, nm, w in g][-30:])
