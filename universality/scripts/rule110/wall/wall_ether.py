"""Ether cut against the wall: semi-infinite ether on the left, cut at bit
s (bits < s zeroed), zeros on the right. For each cut, report the wall
position, when (and with what period) the window next to the wall becomes
periodic, and the defects (non-ether stretches) between the wall and the
far left at the end.

Usage: python wall_ether.py [T] [L]   (L = window width next to the wall)
"""
import sys
from r110 import Wall, ether_rows, bits, defects

T = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
L = int(sys.argv[2]) if len(sys.argv) > 2 else 60
W = T + 400

for s in range(14):
    wl = Wall(W)
    x = wl.eth[0] & ~((1 << s) - 1)
    w0 = (x & -x).bit_length() - 1
    hist = []

    def hook(t, y):
        hist.append((y >> w0) & ((1 << L) - 1))
    x = wl.run(x, T, hook)
    w1 = (x & -x).bit_length() - 1
    # eventual period of the window
    per = None
    for p in range(1, 2000):
        if all(hist[-1 - i] == hist[-1 - i - p] for i in range(3 * p if 3 * p < T // 2 else p)):
            per = p
            break
    # first time from which the window is periodic with that period
    start = None
    if per:
        k = len(hist) - 1 - per
        while k >= 0 and hist[k] == hist[k + per]:
            k -= 1
        start = k + 2
    d = defects(x, w0, w0 + min(W - 100, T))
    print(f"cut {s:2d}: wall bit {w0} -> {w1}; window[{L}] period {per} from t={start}; "
          f"{len(d)} defects; nearest {[(a - w0, b - w0) for a, b in d[-4:]]}")
