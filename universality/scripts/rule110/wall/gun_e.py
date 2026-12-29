"""Cook's gun with one E1 parked ahead (to its left), wall W far behind.
E^n + B -> E^(n+1) in every placement (catalog_chase.txt), so the E should
swallow the gun's B stream and grow without bound.
Usage: python gun_e.py T [J GAP]"""
import sys
from lib import compose
from r110 import step
from classify import gliders
T = int(sys.argv[1])
cases = [(j, g) for j in (0, 5, 10) for g in (20, 48)] if len(sys.argv) < 4 else [(int(sys.argv[2]), int(sys.argv[3]))]
for j, gap in cases:
    row = compose([('g', 'E1', j, 0), ('g', 'gun', 0, gap), ('wall', 13, T + 60)], lead=int(1.4 * T) + 100)
    n = len(row); x = int(row, 2); m = (1 << (n + 4)) - 1
    for t in range(T):
        x = step(x, m)
    g = gliders(x, 30, n - int(0.7 * T) - 60)
    names = [(d, nm[0], w) for d, nm, w in g]
    print(j, gap, 'leftmost:', names[:4], '| count', len(names), flush=True)
