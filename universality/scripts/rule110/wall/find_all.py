"""Search glider cores for Cook's glider periods (minimal insert per width).
Usage: python find_all.py NAME p d Lmax"""
import sys, time, json
from gliders import find
name, p, d, Lmax = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
t = time.time()
f = find(p, d, Lmax)
res = {w: v[0] for w, v in f.items() if w != 0}
print(name, (p, d), {w: (len(v), v[0]) for w, v in sorted(f.items()) if w != 0}, f"{time.time()-t:.1f}s")
