import sys, time
from vis2 import *
from surv import D
def one(spec, side, budget, nmax=26):
    dfa, R = D[(spec, side)]; R = set(R)
    M = mach(spec, side); lent = M[2]
    t0 = time.time(); res = []; n = 6; ex = None
    while time.time() - t0 < budget and n <= nmax:
        gl = gn = 0; un = 0
        for u in wordsR(n, dfa, R):
            for q in lent:
                r, w, sv = visit2(M, q, u)
                if r == '?': un += 1; continue
                for k, s in enumerate(sv):
                    if k:
                        gl = max(gl, s[1] - (n - 1))
                        if s[4] and s[1] - (n - 1) > gn: gn = s[1] - (n - 1); ex = (n, S[q], ''.join(map(str, u)))
        res.append('%d:%d/%d' % (n, gl, gn)); n += 1
    return res, ex
if __name__ == '__main__':
    spec, side, budget = sys.argv[1], sys.argv[2], float(sys.argv[3])
    res, ex = one(spec, side, budget)
    print(spec, side, ' '.join(res), ex, flush=True)
