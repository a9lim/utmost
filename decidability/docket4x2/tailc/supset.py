import sys, itertools, collections, re
from growth import visit_stats, ext
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E
from walkabs import table, mirror
spec, side, Lw, rx = sys.argv[1], sys.argv[2], int(sys.argv[3]), re.compile(sys.argv[4])
T, m = table(mirror(spec) if side == 'R' else spec)
lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
G = collections.Counter(); grow = collections.Counter(); outc = collections.Counter(); notin = 0; n = 0; ex = []
for k in range(Lw + 1):
    for w in itertools.product((0, 1), repeat=k):
        if k and w[-1] == 0: continue
        s = ''.join(map(str, reversed(w)))
        if not rx.fullmatch(s): continue
        n += 1
        for q in lent:
            r, Gs = visit_stats(T, w, q, 100000)
            outc[r] += 1; G.update(Gs)
            rr, v = E.run_visit(T, w, q, 100000)
            if v is not None:
                grow[ext(v) - ext(w)] += 1
                sv = ''.join(map(str, reversed(v)))
                if not rx.fullmatch(sv):
                    notin += 1
                    if len(ex) < 8: ex.append(('ABCD'[q], s, sv))
print('words', n, dict(outc), 'laterG', sorted(G.items()), 'growth', sorted(grow.items()), 'leave R', notin, ex)
