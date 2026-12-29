#!/usr/bin/env python3
"""kdep24.py: does #24's next visit depend on how many clean blocks 00010 precede R?
For R over words of up to N cells and k = 1..K (k >= 2 when R doesn't start with 00), run from the
visit (00010)^k R and report (k', R') of the next visit, flagging R whose R' varies with k."""
import sys, os
from itertools import product
from vcheck import M, run, fmap, HERE, strip
m, p, u, wt = M['24']
tm = fmap.parse(m); pat = fmap.Pat(p)
closed = [fmap.Pat(l.strip()) for l in open(os.path.join(HERE, m + '.closed')) if l.strip()]
def nxt(word):
    tape = {i: int(c) for i, c in enumerate(word)}
    e, vis = run(tm, pat, closed, 2, tape, 0, 200000)
    if len(vis) < 2: return e
    v = vis[1]; j = 0
    while v.startswith(u, j): j += len(u)
    return (j // len(u), v[j:])
N = int(sys.argv[1]); K = int(sys.argv[2])
var = 0; tot = 0
for n in range(N + 1):
    for ws in product('01', repeat=n):
        R = ''.join(ws)
        if R.startswith(u): continue
        ks = range(1 if R.startswith('00') else 2, K + 1)
        res = [(k, nxt(u * k + R)) for k in ks]
        tot += 1
        outs = set((r[1] if isinstance(r, tuple) else r) for k, r in res)
        shifts = set((r[0] - k) for k, r in res if isinstance(r, tuple))
        if len(outs) > 1 or len(shifts) > 1:
            var += 1
            if var <= 12: print(R, res)
print('R words', tot, 'k-dependent', var)
