import sys, collections
from cex import exact_c
from nfast import nerode_fast
from tryext import check_dfa, run
spec, side, L = sys.argv[1], sys.argv[2], int(sys.argv[3])
S = exact_c(spec, side, L)
c = collections.Counter(len(t) for t in S)
print(spec, side, L, len(S), [c[k] for k in range(L - 4, L + 1)], flush=True)
seen = set(); n = 0
for d in range(1, L - 8):
    r = nerode_fast(S, L - 2, d)
    if r is None: continue
    dfa, R = r
    cc = check_dfa(dfa, R, S, L - 2)
    if any(a != b for k, a, b in cc) or (dfa, R) in seen: continue
    seen.add((dfa, R)); n += 1
    print('d', d, 'classes', len(dfa), flush=True)
    for K, sim in [(3, 3), (5, 3), (5, 5), (7, 7)]:
        for fam, wt in [('extent', None), ('esc', None), ('esc', 'zeros'), ('esc', 'ones')]:
            print('  ', K, sim, fam, wt, run(spec, side, K, sim, dfa, R, wt, fam, lim=60), flush=True)
    if n >= 2: break
