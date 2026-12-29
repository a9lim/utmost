#!/usr/bin/env python3
"""vmap.py MACHINE EVTC PATTERN L K: for each config of PATTERN (one free left side .*) with |free| = L,
run (evtc checked every step) to the next visit of PATTERN; tabulate the outcome and the last K cells of
the left word at the next visit (tape order), and the first visit index."""
import sys, itertools
from collections import Counter, defaultdict
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-adee6d9ee4b9130b5/decidability/docket4x2/narrow')
import fmap
m, ev, pat, L, K = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
tm = fmap.parse(m)
pats = [fmap.Pat(l.strip()) for l in open(ev) if l.strip()]
P = fmap.Pat(pat)
def bounds(tape, p):
    nz = [k for k, v in tape.items() if v]
    return (min(nz + [p]), max(nz + [p]))
def inset(PP, q, tape, p):
    lo, hi = bounds(tape, p)
    return any(X.match(q, tape, p, lo, hi) for X in PP)
res = Counter()
nxt = Counter()
steps = Counter()
for cfg in fmap.starts(P, L):
    q, tape, p, w = cfg
    tape = dict(tape)
    for t in range(1, 50000):
        s = tape.get(p, 0)
        a = tm[q, s]
        if a is None:
            res['halt'] += 1; steps['halt', t // 50] += 1; break
        wr, d, q = a
        tape[p] = wr; p += d
        if inset(pats, q, tape, p):
            res['closed'] += 1; break
        if inset([P], q, tape, p):
            lo, hi = bounds(tape, p)
            word = ''.join(str(tape.get(k, 0)) for k in range(p - K, p))
            res['visit'] += 1; nxt[word] += 1; break
    else:
        res['run'] += 1
print(dict(res))
for k, v in nxt.most_common(40):
    print('  ', k, v)
