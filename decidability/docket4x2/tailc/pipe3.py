import sys, pickle, os, time, collections
from cex import exact_c
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import tailcert as TC
from nfast import nerode_fast
from tryext import check_dfa, run
CFG = [(5, 3, None, 'extent'), (5, 5, None, 'extent'), (7, 7, None, 'extent'), (3, 3, None, 'extent'),
       (9, 9, None, 'extent'), (5, 5, 'ones', 'extent'), (5, 5, 'zeros', 'extent'),
       (7, 7, 'zeros', 'lex'), (7, 7, 'ones', 'lex')]
def side(spec, sd, L, dmax=16, lim=60, log=print):
    t0 = time.time()
    S = exact_c(spec, sd, L)
    c = collections.Counter(len(t) for t in S)
    log('%s %s exact L=%d %.0fs %s' % (spec, sd, L, time.time() - t0, ' '.join(str(c[i]) for i in range(L + 1))))
    seen = set()
    for d in range(1, dmax + 1):
        if L - 2 - d < 6: break
        r = nerode_fast(S, L - 2, d)
        if r is None: continue
        dfa, R = r
        cc = check_dfa(dfa, R, S, L)
        bad = [(k, a, b) for k, a, b in cc if a != b and k <= L - 2]
        log('   d %d classes %d mismatches %d %s' % (d, len(dfa), len(bad), bad[:3]))
        if bad or (dfa, frozenset(R)) in seen: continue
        seen.add((dfa, frozenset(R)))
        for K, sim, wt, fam in CFG:
            res, t = run(spec, sd, K, sim, dfa, R, wt, fam, lim=lim)
            log('     K %d sim %d %s %s: %s %.1fs' % (K, sim, wt, fam, res[:70], t))
            if res.startswith('pass'):
                pickle.dump((dfa, R, K, sim, wt, fam, d, L), open('pass_%s_%s.pkl' % (spec, sd), 'wb'))
                return 'PASS %s %s d=%d classes=%d K=%d sim=%d %s %s' % (spec, sd, d, len(dfa), K, sim, wt, fam)
    return 'FAIL %s %s' % (spec, sd)
if __name__ == '__main__':
    spec, sd, L = sys.argv[1], sys.argv[2], int(sys.argv[3])
    print(side(spec, sd, L, int(sys.argv[4]) if len(sys.argv) > 4 else 16, log=lambda s: print(s, flush=True)), flush=True)
