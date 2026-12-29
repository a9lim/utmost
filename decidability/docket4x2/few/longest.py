#!/usr/bin/env python3
"""longest.py MACHINE STATE SIDE LEN [K]: the K exempt words of LEN cells (first cell 0 if PREFIX)
with the most visits, exhaustively. Few lane."""
import sys
import itertools
from visits import parse, chain, rl
m, st, side, ln = sys.argv[1], ord(sys.argv[2]) - 65, sys.argv[3], int(sys.argv[4])
k = int(sys.argv[5]) if len(sys.argv) > 5 else 10
pre = sys.argv[6] if len(sys.argv) > 6 else ''
tm = parse(m)
res = []
from collections import Counter
cnt = Counter()
for bits in itertools.product('01', repeat=ln):
    w = pre + ''.join(bits)
    out, r, t = chain(tm, st, side, w, int(__import__("os").environ.get("STEPS", "3000")))
    cnt[(r, len(out) - 1)] += 1
    res.append((len(out), t, r, out))
res.sort(key=lambda x: (-x[0], -x[1]))
print(sorted(cnt.items()))
for n, t, r, out in res[:k]:
    print(r, t, ' -> '.join(rl(x) for x in out))
