#!/usr/bin/env python3
"""tok24.py N: #24's visits as tokens. A visit word is (00010)^k R (strip); the right pass reads R
in tokens 0 1^k 0 from C-mode up to a pivot 1. Prints, for every free word of up to N cells, the
first visit pair as tokens(R) | rest -> tokens(R') | rest', grouped by the first form."""
import sys, os
from itertools import product
from vcheck import M, run, start, fmap, HERE, strip
from collections import defaultdict
m, p, u, wt = M['24']
tm = fmap.parse(m); pat = fmap.Pat(p)
closed = [fmap.Pat(l.strip()) for l in open(os.path.join(HERE, m + '.closed')) if l.strip()]
def toks(R):
    ks = []; i = 0
    while True:
        if i >= len(R): return ks, None, ''
        if R[i] == '1': return ks, 'p', R[i+1:]
        j = i + 1
        while j < len(R) and R[j] == '1': j += 1
        if j >= len(R): return ks + ['%d..' % (j - i - 1)], None, ''
        ks.append(j - i - 1); i = j + 1
def fmt(R):
    ks, piv, rest = toks(R)
    return '[%s]%s%s' % (','.join(map(str, ks)), ' 1 ' if piv else ' end', rest)
N = int(sys.argv[1])
seen = {}
for n in range(N + 1):
    for ws in product('01', repeat=n):
        tape, pos = start(pat, ''.join(ws))
        e, vis = run(tm, pat, closed, 2, tape, pos, 200000)
        for x, y in zip(vis, vis[1:]):
            a, b = strip(x, u), strip(y, u)
            seen[a] = b
for a in sorted(seen, key=lambda s: (len(s), s))[:int(sys.argv[2]) if len(sys.argv) > 2 else 60]:
    print('%-24s %-34s -> %-24s %s' % (a, fmt(a), seen[a], fmt(seen[a])))
