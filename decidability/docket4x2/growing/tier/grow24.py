#!/usr/bin/env python3
"""grow24.py N: #24's stripped visit map R -> R' over every R of up to N cells (k = 2 clean blocks
before R): the distribution of |R'| - |R| (rstripped), and the R where it is >= 0."""
import sys
from itertools import product
from collections import Counter
exec(open('kdep24.py').read().split('N = int')[0])
N = int(sys.argv[1]); c = Counter(); ex = []
mp = {}
for n in range(N + 1):
    for ws in product('01', repeat=n):
        R = ''.join(ws).rstrip('0')
        if R != ''.join(ws) or R.startswith(u): continue
        r = nxt(u * 2 + R)
        if not isinstance(r, tuple): c[r] += 1; continue
        mp[R] = r
        d = len(r[1]) - len(R); c[d] += 1
        if d >= 0: ex.append((R, r))
print(sorted(c.items(), key=lambda t: str(t[0])))
for R, r in ex[:40]: print('  %-16s -> k%+d %s' % (R, r[0] - 2, r[1]))
