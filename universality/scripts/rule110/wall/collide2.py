"""All collisions of LEFT (any phase) with RIGHT, distinct outcomes.
Varies the left glider's phase j over its period and the gap over 28 cells
(two ether periods), so every relative placement is covered.
Usage: python collide2.py LEFT RIGHT [T]"""
import sys
from lib import SPEC
from collide import collide
a, b = sys.argv[1], sys.argv[2]
T = int(sys.argv[3]) if len(sys.argv) > 3 else 600
seen = {}
for ja in range(SPEC[a][0]):
    for gap in range(10, 38):
        out = collide(a, b, ja, 0, gap, T)
        names = tuple(n for n, d in out)
        seen.setdefault(names, []).append((ja, gap))
for k, v in sorted(seen.items(), key=lambda kv: -len(kv[1])):
    print(f"{a}+{b} -> {list(k)}  x{len(v)}  e.g. {v[:3]}")
