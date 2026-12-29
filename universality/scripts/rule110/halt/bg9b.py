"""ether | bg9 | wall with a long ether strip, so the left front's A gliders
arrive late (after about 1.5 x the ether length). For each phase pair: the
first step at which the wall leaves the P3 cycle (or None within T).
Usage: python3 bg9b.py [ether_periods] [bg9_periods] [T]
"""
import sys
from collections import Counter
def step(x): return (x & ~(x >> 1)) | (x ^ (x << 1))
def suf(x, k): return x & ((1 << k) - 1)
W, E = "001111011", "00010011011111"
NE = int(sys.argv[1]) if len(sys.argv) > 1 else 220
NB = int(sys.argv[2]) if len(sys.argv) > 2 else 30
T = int(sys.argv[3]) if len(sys.argv) > 3 else 2500
cyc = [0b01111, 0b11001, 0b11011]
out = Counter(); firsts = []
for ce in range(14):
    for cb in range(9):
        s = (''.join(E[(i + ce) % 14] for i in range(14 * NE)) + ''.join(W[(i + cb) % 9] for i in range(9 * NB))).rstrip('0')
        y = int(s, 2); o = None; left = None
        for t in range(T):
            v = suf(y, 5)
            if o is None and t > 20:
                o = next((k for k in range(3) if cyc[(t + k) % 3] == v), None)
                if o is None: left = t; break
            elif o is not None and v != cyc[(t + o) % 3]: left = t; break
            y = step(y)
        firsts.append(left)
print(f"ether {14*NE} cells, bg9 {9*NB} cells: wall leaves P3 at (sorted, None = stayed {T}):")
print(sorted(firsts, key=lambda v: (v is None, v)))
