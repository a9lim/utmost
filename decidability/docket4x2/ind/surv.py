import os
import sys, time
from vis import *
D = {}
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'catd', 'dfas.tsv')):
    f = l.rstrip('\n').split('\t'); D[(f[0], f[1])] = eval(f[4])
def one(spec, side, budget):
    dfa, R = D[(spec, side)]; R = set(R)
    M = mach(spec, side); lent = M[2]
    t0 = time.time(); res = []
    n = 6
    while time.time() - t0 < budget and n <= 26:
        g = gl = 0; un = 0; ex = None
        for u in wordsR(n, dfa, R):
            for q in lent:
                r, w, sv = visit(M, q, u, subs=True)
                if r == '?': un += 1; continue
                if isinstance(r, int): g = max(g, len(w) - n)
                for k, s in enumerate(sv):
                    if k and s[1] - (n - 1) > gl: gl = s[1] - (n - 1); ex = (S[q], ''.join(map(str, u)))
        res.append('%d:%d/%d/%d' % (n, g, gl, un)); n += 1
    return res, ex
if __name__ == '__main__':
    spec, side, budget = sys.argv[1], sys.argv[2], float(sys.argv[3])
    res, ex = one(spec, side, budget)
    print(spec, side, ' '.join(res), ex, flush=True)
