import sys, pickle
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import tailcert as TC
S = pickle.load(open(sys.argv[1], 'rb')); L = int(sys.argv[2])
for d in range(int(sys.argv[3]), int(sys.argv[4])):
    r = TC.nerode(S, L, d)
    if r is None: print('d', d, 'no DFA', flush=True); continue
    dis = TC.disagree(r[0], r[1], S, min(L, 18))
    print('d', d, 'classes', len(r[0]), 'disagree', dis, flush=True)
