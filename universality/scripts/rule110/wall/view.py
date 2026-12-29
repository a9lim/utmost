"""Spacetime picture next to the wall: python view.py NAME q T0 T1 width [gap]
Prints cells [wall+width .. wall] for t in [T0, T1)."""
import sys
from lib import compose
from r110 import step, bits
name, q, T0, T1, wd = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
gap = int(sys.argv[6]) if len(sys.argv) > 6 else 30
items = [('g', nm, 0, gap) for nm in name.split(',')] + [('wall', q, gap)]
row = compose(items, lead=T1 + 100)
n = len(row); x = int(row, 2); m = (1 << (n + 50)) - 1
for t in range(T1):
    if t >= T0:
        print('%4d ' % t + bits(x, 0, wd).replace('0', '.').replace('1', '#'))
    x = step(x, m)
