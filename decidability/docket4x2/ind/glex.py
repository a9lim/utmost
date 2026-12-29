import sys
from vis import *
from surv import D
spec, side, n0, n1 = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
dfa, R = D[(spec, side)]; R = set(R); M = mach(spec, side)
for n in range(n0, n1 + 1):
    best = 0; exs = []
    for u in wordsR(n, dfa, R):
        for q in M[2]:
            r, w, sv = visit(M, q, u, subs=True)
            for k, s in enumerate(sv):
                if k:
                    gl = s[1] - (n - 1)
                    if gl > best: best = gl; exs = []
                    if gl == best and len(exs) < 4: exs.append((S[q], ''.join(map(str, u)), [(S[t[0]], t[1], S[t[2]] if isinstance(t[2], int) else t[2], t[3]) for t in sv]))
    print(n, best); [print('   ', e) for e in exs]
