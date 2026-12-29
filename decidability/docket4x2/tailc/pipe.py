import sys, pickle, os, time, collections
from exact import exact_tails
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import tailcert as TC
from tryext import check_dfa, run
def get_exact(spec, side, L, steps=100000):
    fn = 'ex_%s_%s_%d.pkl' % (spec, side, L)
    if os.path.exists(fn): return pickle.load(open(fn, 'rb'))
    T, lent, S, sh, unk = exact_tails(spec, side, L, steps)
    pickle.dump(S, open(fn, 'wb'))
    return S
def dfas(S, L, dmin=1, dmax=20):
    out = []
    for d in range(dmin, dmax + 1):
        if L - 2 - d < 6: break
        r = TC.nerode(S, L - 2, d)
        if r is None: continue
        dfa, R = r
        cc = check_dfa(dfa, R, S, L)
        bad = sum(1 for k, a, b in cc if a != b and k <= L - 2)
        out.append((d, len(dfa), bad, dfa, R))
        print('   d', d, 'classes', len(dfa), 'count mismatches', bad, [(k, a, b) for k, a, b in cc if a != b][:4], flush=True)
    return out
if __name__ == '__main__':
    spec, side, L = sys.argv[1], sys.argv[2], int(sys.argv[3])
    t0 = time.time()
    S = get_exact(spec, side, L)
    c = collections.Counter(len(t) for t in S)
    print(spec, side, 'exact', L, '%.0fs' % (time.time() - t0), ' '.join(str(c[i]) for i in range(L + 1)), flush=True)
    seen = set()
    for d, n, bad, dfa, R in dfas(S, L):
        if bad or (dfa, frozenset(R)) in seen: continue
        seen.add((dfa, frozenset(R)))
        for K, sim, wt, fam in [(5, 3, None, 'extent'), (5, 5, None, 'extent'), (7, 7, None, 'extent'), (9, 9, None, 'extent'),
                                 (3, 3, None, 'extent'), (5, 5, 'ones', 'extent'), (5, 5, 'zeros', 'extent'),
                                 (7, 7, 'zeros', 'lex'), (7, 7, 'ones', 'lex')]:
            r, t = run(spec, side, K, sim, dfa, R, wt, fam, lim=60)
            print('   ', d, n, K, sim, wt, fam, r[:70], '%.1fs' % t, flush=True)
            if r.startswith('pass'):
                pickle.dump((dfa, R, K, sim, wt, fam), open('pass_%s_%s.pkl' % (spec, side), 'wb'))
                print('PASS', spec, side, d, n, K, sim, wt, fam, flush=True)
                sys.exit(0)
