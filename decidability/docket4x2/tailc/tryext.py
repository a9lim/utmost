import sys, pickle, signal, time, itertools
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import tailcert as TC
import extcert as E
import lexcert as LX
from walkabs import mirror
E.STEPS = 20000
def _al(*a): raise TimeoutError
signal.signal(signal.SIGALRM, _al)
def check_dfa(dfa, R, S, L):
    """disagreements on words of up to L cells, by enumerating the DFA's language restricted to length L
    against S (the exact tails)"""
    bad = 0
    # count words accepted of each length via DP, compare with S counts
    import collections
    cnt = collections.Counter(len(t) for t in S)
    # number of nonblank words u of length k (last cell 1) with class in R
    # DP over reverse reading: start class 0, first symbol read is the far end (must be 1)
    dist = collections.Counter({dfa[0][1]: 1})
    out = []
    for k in range(1, L + 1):
        acc = sum(c for l, c in dist.items() if l in R)
        out.append((k, acc, cnt[k]))
        nd = collections.Counter()
        for l, c in dist.items():
            for x in (0, 1): nd[dfa[l][x]] += c
        dist = nd
    return out
def run(spec, side, K, sim, dfa, R, wt=None, fam='extent', lim=60):
    sp = mirror(spec) if side == 'R' else spec
    signal.alarm(lim); t0 = time.time()
    try:
        if fam == 'extent':
            M = E.Machine(sp, K, dfa=dfa, R=R, strata=True, sim=sim, wt=wt, vw=wt is not None)
        elif fam == 'esc':
            import esccert as ES
            M = ES.EM(sp, K, dfa=dfa, R=R, strata=True, sim=sim, wt=wt, vw=wt is not None)
        else:
            M = LX.Machine(sp, K, dfa=dfa, R=R, wt=wt, sim=sim)
        r = M.analyze()
        return r + (' cost %d' % M.cost if r == 'pass' else '') + (' empty %d' % len(M.empty) if r == 'pass' and fam == 'esc' else ''), time.time() - t0
    except (E.Fail, LX.Fail if hasattr(LX, 'Fail') else E.Fail) as e: return str(e), time.time() - t0
    except TimeoutError: return 'timeout', lim
    finally: signal.alarm(0)
if __name__ == '__main__':
    spec, side, pkl, L, d = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
    S = pickle.load(open(pkl, 'rb'))
    r = TC.nerode(S, L, d)
    dfa, R = r
    print('classes', len(dfa), 'R', len(R))
    print(check_dfa(dfa, R, S, L + 2))
    pickle.dump((dfa, R), open('dfa_%s_%s.pkl' % (spec, side), 'wb'))
    for K, sim in [(3, 3), (5, 3), (5, 5), (7, 5), (7, 7), (9, 9)]:
        for wt in [None]:
            print(K, sim, wt, run(spec, side, K, sim, dfa, R, wt), flush=True)
