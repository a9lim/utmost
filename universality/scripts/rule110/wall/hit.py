"""Send one glider at each stable wall type and read the result.
Usage: python hit.py NAME [T] [gap]"""
import sys
from lib import compose, SPEC
from r110 import Wall
from classify import wall_type, wall_bit, gliders
name = sys.argv[1]
T = int(sys.argv[2]) if len(sys.argv) > 2 else 600
gap = int(sys.argv[3]) if len(sys.argv) > 3 else 40
for q in [13, 11, 9, 7, 3, 12, 10, 6]:
    row = compose([('g', name, 0, 0), ('wall', q, gap)], lead=T + 100)
    n = len(row)
    x = int(row, 2)
    wl = Wall(n + 50)
    # align the forced ether with the row's left end: recompute rows from x
    from r110 import ether_rows, step
    m = (1 << (n + 50)) - 1
    hist = []
    for t in range(T):
        x = step(x, m)
        hist.append(x)
    w = wall_bit(x)
    # settled?  window of 80 cells next to the wall periodic with period 7
    win = lambda y: (y >> w) & ((1 << 80) - 1)
    settle = None
    for k in range(T - 8, 0, -1):
        if win(hist[k]) != win(hist[k + 7 if k + 7 < T else k]):
            settle = k + 1
            break
    g = gliders(x, w, w + T)
    print(f"{name} -> wall q={q:2d}: wall bit {wall_bit(int(row,2))}->{w}, type -> {wall_type(x)}, "
          f"settled by t~{settle}; out: {[(d, nm) for d, nm, wd in g]}")
