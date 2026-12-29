"""Beam search over words built by prepending tokens 0, 11, 10 for large growth of M4's A visit.
Dedupe on the visit's result (state, output) for words reached by the same last token class.
usage: beam.py B MAXCELLS SEED"""
import sys, random
sys.path.insert(0, '.')
from cvis import A
B, MAXN, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
random.seed(seed)
import itertools
cur = {}
for n in range(1, 10):
    for t in itertools.product('01', repeat=n - 1):
        w = ''.join(t) + '1'
        r = A(w)
        if isinstance(r, str): continue
        cur[w] = (len(r[1]) - len(w), r)
best = 0
for step in range(MAXN):
    nxt = {}; seenres = {}
    for x, (g, r) in cur.items():
        for tk in ('0', '11', '10'):
            w = tk + x
            if len(w) > MAXN: continue
            rr = A(w)
            if isinstance(rr, str): continue
            gg = len(rr[1]) - len(w)
            key = (rr, tk == '10' and x[:6])
            if key in seenres: continue
            seenres[key] = 1
            nxt[w] = (gg, rr)
            if gg > best:
                best = gg; print('g=%d n=%d %s -> %s' % (gg, len(w), w, rr), flush=True)
    items = sorted(nxt.items(), key=lambda kv: (-kv[1][0], random.random()))
    cur = dict(items[:B])
    if not cur: break
    if step % 10 == 0: print('step', step, 'beam', len(cur), 'top', items[0][1][0], file=sys.stderr, flush=True)
