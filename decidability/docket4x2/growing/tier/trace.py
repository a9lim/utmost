#!/usr/bin/env python3
"""trace.py RANK WORD [MAXLINES]: the run from the exempt configuration with free word WORD, one line
per step with absolute positions (head in brackets), up to the end or MAXLINES lines; visits marked *."""
import sys, os
from vcheck import M, start, fmap, HERE
rk = sys.argv[1].lstrip('#'); W = sys.argv[2]; ML = int(sys.argv[3]) if len(sys.argv) > 3 else 200
m, p, u, wt = M[rk]; tm = fmap.parse(m); pat = fmap.Pat(p)
closed = [fmap.Pat(l.strip()) for l in open(os.path.join(HERE, m + '.closed')) if l.strip()]
tape, pos = start(pat, W); q = min(pat.states)
lo0 = min(list(tape) + [pos]) - 3; hi0 = max(list(tape) + [pos]) + 6
for t in range(ML):
    lo = min(list(tape) + [pos]); hi = max(list(tape) + [pos])
    vis = pat.match(q, tape, pos, lo, hi)
    cl = t and any(c.match(q, tape, pos, lo, hi) for c in closed)
    s = ''.join(('[%d]' if i == pos else '%d') % tape.get(i, 0) for i in range(min(lo0, pos), max(hi0, pos) + 1))
    print('%4d %s%s %s%s' % (t, 'ABCD'[q], '*' if vis else ' ', s, '  closed' if cl else ''))
    if cl: break
    tr = tm[q, tape.get(pos, 0)]
    if tr is None: print('halt'); break
    w, d, q = tr; tape[pos] = w; pos += d
