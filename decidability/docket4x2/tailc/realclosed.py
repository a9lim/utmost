"""Sample words of the DFA's language (lengths lo..hi), run visits, check the words left are in it."""
import sys, random, pickle
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E, tailcert as TC, tailccert as TCC
from walkabs import table, mirror
def sample(dfa, R, n, rng):
    """a uniform-ish random word of n cells (far end nonblank) in the language: backward counting"""
    d = len(dfa)
    # cnt[k][l] = number of ways to finish k more cells from class l into R
    cnt = [[1 if l in R else 0 for l in range(d)]]
    for k in range(1, n + 1):
        cnt.append([sum(cnt[k - 1][dfa[l][x]] for x in (0, 1)) for l in range(d)])
    l = dfa[0][1]; w = [1]
    if cnt[n - 1][l] == 0: return None
    for k in range(n - 1, 0, -1):
        opts = [x for x in (0, 1) if cnt[k - 1][dfa[l][x]] > 0]
        wts = [cnt[k - 1][dfa[l][x]] for x in opts]
        x = rng.choices(opts, wts)[0]; w.append(x); l = dfa[l][x]
    return tuple(reversed(w))   # w was read far end first; the tuple is top first
spec, side, L, d0 = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
lo, hi, N = int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
fn = 'dfa_%s_%s_%d_%d.pkl' % (spec, side, L, d0)
try: dfa, R = pickle.load(open(fn, 'rb'))
except FileNotFoundError:
    from cex import exact_c
    S = exact_c(spec, side, L)
    dfa, R = TC.nerode(S, L - 2, d0); pickle.dump((dfa, R), open(fn, 'wb'))
T, _ = table(mirror(spec) if side == 'R' else spec)
lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
rng = random.Random(1); bad = 0; tot = 0; outc = {}
for i in range(N):
    n = rng.randint(lo, hi); w = sample(dfa, R, n, rng)
    if w is None: continue
    for q in lent:
        r, v = E.run_visit(T, w, q, 200000)
        outc[r if isinstance(r, str) else 'C'] = outc.get(r if isinstance(r, str) else 'C', 0) + 1
        if v is None: continue
        tot += 1
        if TC.cls_of(dfa, v) not in R:
            bad += 1
            if bad <= 5: print('leaves', 'ABCD'[q], ''.join(map(str, reversed(w))), '->', ''.join(map(str, reversed(v))))
print('classes', len(dfa), 'visits', outc, 'left the language', bad, 'of', tot)
