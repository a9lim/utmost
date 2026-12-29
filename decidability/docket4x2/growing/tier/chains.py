#!/usr/bin/env python3
"""chains.py RANK WORD...: the visit chain (visit words, nearest the frontier first) from each free word."""
import sys
from vcheck import M, run, start, fmap, HERE, strip, measure
import os
rk = sys.argv[1].lstrip('#')
m, p, u, wt = M[rk]
tm = fmap.parse(m); pat = fmap.Pat(p)
closed = [fmap.Pat(l.strip()) for l in open(os.path.join(HERE, m + '.closed')) if l.strip()]
for word in sys.argv[2:]:
    tape, pos = start(pat, word)
    e, vis = run(tm, pat, closed, min(pat.states), tape, pos, 200000)
    print(word, e)
    for v in vis:
        print('   %-40s strip %-30s %.2f' % (v, strip(v, u), measure(v, u, wt)))
