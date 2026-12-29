import sys, pickle
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E
from walkabs import mirror
E.STEPS = 20000
spec, side, K, sim = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
import tailccert as TCC
L = int(sys.argv[5])
for d, dfa, R in TCC.tail_dfas(spec, side, L):
    print('d', d, 'classes', len(dfa))
    M = E.Machine(mirror(spec) if side == 'R' else spec, K, dfa=dfa, R=R, strata=True, sim=sim)
    # replicate analyze's first part
    M.base, M.found = M.blank_visits()
    M.fullkeys = [(q, f) for q in M.lent for l in sorted(M.R - {0}) for f in M.allref(K, (), l)]
    wstarts = [(q, x, ((), l)) for q in range(M.m) for x in range(M.n) for l in range(M.d)]
    vstarts = [(q, x, a0) for q, f in M.fullkeys for x, a0 in M.heads(f)]
    M.fixpoint()
    for q, x, a in vstarts + wstarts: M.proc(q, x, a, 0)
    M.fixpoint()
    bad = [(k, o) for k, outs in M.S.items() if M.rtype(k[1]) for o in outs if o is not None and not M.rtype(o[1])]
    print(len(bad), 'bad outcomes of', len(M.S), 'keys')
    def show(a):
        p, l = a
        return ''.join(map(str, reversed(p))) + '|' + str(l)
    for k, o in bad[:12]:
        print('  ', 'ABCD'[k[0]], show(k[1]), '->', 'ABCD'[o[0]], show(o[1]), 'g', o[2])
    break
