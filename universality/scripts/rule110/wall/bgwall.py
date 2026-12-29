"""Each small background X between ether (left) and the wall.
Row = ether + X repeated to about K cells + X's cells up to its last 1.
Reports the ether/X interface position over time (rightmost bit that is
in an ether window, measured from the wall) and whether the window next to
the wall is periodic.  Usage: python bgwall.py PMAX K T"""
import sys
from backgrounds import cycles
from gliders import ether_word
from r110 import step, bits, ETHER
E = ''.join(map(str, ETHER)); EE = E * 4
pmax, K, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])


def ether_front(x, hi):
    """smallest bit b such that bits [b, b+28) are ether (scan from the wall)."""
    s = bits(x, 0, hi)
    n = len(s)
    for i in range(n - 28, -1, -1):      # i = string index, bit = n-1-i
        if s[i:i + 28] in EE:
            return n - 1 - (i + 27)
    return None


for p in range(2, pmax + 1):
    for row, L, Tp, k in cycles(p):
        if row == E:
            continue
        X = row * (K // p + 1)
        X = X[:X.rfind('1') + 1]
        lead = int(1.4 * T) + 100
        r = ether_word(0, lead) + X
        n = len(r); x = int(r, 2); m = (1 << (n + 4)) - 1
        fr = []
        hist = []
        for t in range(1, T + 1):
            x = step(x, m)
            if t in (T // 4, T // 2, 3 * T // 4, T):
                fr.append(ether_front(x, len(X) + 400))
            if t > T - 300:
                hist.append(x & ((1 << 60) - 1))
        per = next((q for q in range(1, 150) if all(hist[-1 - i] == hist[-1 - i - q] for i in range(q))), None)
        print(f"X={row} (p {p}, period {Tp}, shift {k}): ether front at T/4..T: {fr}; wall window period {per}")
