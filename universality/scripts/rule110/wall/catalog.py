"""Two-glider collision catalog: every relative placement (left glider's
phase over its period x six spatial offsets 14 apart), distinct outcomes.
Usage: python catalog.py T LEFTS RIGHTS   (comma lists)"""
import sys
from lib import SPEC
from collide import collide
T = int(sys.argv[1])
lefts, rights = sys.argv[2].split(','), sys.argv[3].split(',')
for a in lefts:
    for b in rights:
        seen = {}
        for ja in range(SPEC[a][0]):
            for k in range(6):
                out = collide(a, b, ja, 0, 12 + 14 * k, T)
                names = tuple(n for n, d in out)
                seen.setdefault(names, []).append((ja, 12 + 14 * k))
        res = '; '.join(f"{' '.join(k) or '(nothing)'} x{len(v)}" for k, v in sorted(seen.items(), key=lambda kv: -len(kv[1])))
        print(f"{a} + {b}: {res}", flush=True)
