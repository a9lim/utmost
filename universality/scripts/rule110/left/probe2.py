"""probe.py's set-up, drawn: python probe2.py STATE GLIDER DIST T EVERY X0rel WIDTH [squeeze]"""
import sys
from probe import build
from r110 import *
from spacetime import picture
st = int(sys.argv[1]); g = sys.argv[2]; dist = int(sys.argv[3]); T = int(sys.argv[4])
every = int(sys.argv[5]); x0 = int(sys.argv[6]); width = int(sys.argv[7]); sq = int(sys.argv[8]) if len(sys.argv) > 8 else 2
D = 700
gw = GLIDERS.get(g, g if set(g) <= {'0', '1'} else '')
row, gpos = build(st, D, gw, dist, 2 * T + 400)
pad = T + 20
s = '0' * pad + row + '0' * 20
W = len(s); x = from_str(s); mask = (1 << W) - 1
rows = {}
for t in range(T + 1):
    if t % every == 0: rows[t] = to_str(x, W)
    x = step(x, mask)
print(picture(rows, sorted(rows), pad + gpos + x0, width, sq))
