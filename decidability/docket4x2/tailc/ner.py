import sys, pickle, os
from exact import exact_tails
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import tailcert as TC
spec, side, L = sys.argv[1], sys.argv[2], int(sys.argv[3])
fn = 'ex_%s_%s_%d.pkl' % (spec, side, L)
if os.path.exists(fn): S = pickle.load(open(fn, 'rb'))
else:
    T, lent, S, sh, unk = exact_tails(spec, side, L)
    pickle.dump(S, open(fn, 'wb'))
Leff = L - 2   # near L the suffix closure is incomplete
for d in range(1, 12):
    if Leff - d < 4: break
    r = TC.nerode(S, Leff, d)
    if r is None: print('d', d, 'no DFA'); continue
    dis = TC.disagree(r[0], r[1], S, min(Leff, 16))
    print('d', d, 'classes', len(r[0]), 'disagree', dis, flush=True)
