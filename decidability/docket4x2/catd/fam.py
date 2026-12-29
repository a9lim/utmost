import sys
from vp import *
spec, side, q = sys.argv[1:4]
T, m, lent = mach(spec, side)
q = S.index(q)
for fam in sys.argv[4:]:
    pre, blk, suf = fam.split(':')
    row = []
    for k in range(0, 12):
        u = tuple(int(c) for c in pre + blk * k + suf)
        r = visit(T, q, u, steps=5000000)
        row.append(str(len(r[1]) - len(norm(u))) if isinstance(r[0], int) else r[0])
    print(fam, ' '.join(row))
