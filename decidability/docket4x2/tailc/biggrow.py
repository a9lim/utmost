import sys, itertools, collections, pickle, os
from growth import ext
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E
from walkabs import table, mirror
spec, side, Lw, gmin = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
T, m = table(mirror(spec) if side == 'R' else spec)
lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
for k in range(Lw + 1):
    for w in itertools.product((0, 1), repeat=k):
        if k and w[-1] == 0: continue
        for q in lent:
            rr, v = E.run_visit(T, w, q, 100000)
            if v is not None and ext(v) - ext(w) >= gmin:
                print('ABCD'[q], ''.join(map(str, reversed(w))), '->', 'ABCD'[rr], ''.join(map(str, reversed(v))), ext(v) - ext(w))
