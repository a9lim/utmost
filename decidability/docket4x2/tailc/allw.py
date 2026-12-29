import sys, itertools, collections, pickle, os
from growth import visit_stats, ext
from exact import exact_tails
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E
from walkabs import table, mirror
spec, side, Lw = sys.argv[1], sys.argv[2], int(sys.argv[3])
T, m = table(mirror(spec) if side == 'R' else spec)
lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
fn = 'ex_%s_%s_%d.pkl' % (spec, side, 22)
S = pickle.load(open(fn, 'rb')) if os.path.exists(fn) else None
for which in ['all', 'tails']:
    G = collections.Counter(); grow = collections.Counter(); outc = collections.Counter()
    for k in range(Lw + 1):
        for w in itertools.product((0, 1), repeat=k):
            if k and w[-1] == 0: continue
            if which == 'tails' and (S is None or w not in S): continue
            for q in lent:
                r, Gs = visit_stats(T, w, q, 100000)
                outc[r] += 1; G.update(Gs)
                rr, v = E.run_visit(T, w, q, 100000)
                if v is not None: grow[ext(v) - ext(w)] += 1
    print(which, dict(outc), 'laterG', sorted(G.items()), 'growth', sorted(grow.items()))
