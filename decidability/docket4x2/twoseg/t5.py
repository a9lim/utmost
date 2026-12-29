# for every cell process (state q arriving at top cell x over u), the sequence of sub-visits and their growths
from sim import *
import collections, sys
spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
DFA, RR = (eval(sys.argv[4]), set(eval(sys.argv[5]))) if len(sys.argv) > 5 else (((0,1),(1,1)), {0,1})
M = mach(spec, side)
T2, m, lent, lf = M
def cellproc(q, x, u):
    """returns list of (q2, g, r) sub-visits, and final"""
    subs = []
    cur = u
    while True:
        a = T2[q*2+x]
        if a is None: return subs, 'H'
        w, d, q2 = a
        if d == -1: return subs, (q2,)
        # sub-visit q2 on cur
        r, w1, mx = visit(M, q2, cur)
        if not isinstance(r, int): return subs + [(q2, r, None, len(cur))], r
        subs.append((q2, len(w1) - len(cur), r, len(cur), mx >= len(cur)))
        cur = w1; x = w; q = r
pair = collections.Counter(); ex = {}
for n in range(0, N+1):
    for u in wordsR(n, DFA, RR):
        for q in lent:
            for x in (0,1):
                subs, fin = cellproc(q, x, u)
                gs = [sv for sv in subs if sv[2] is not None]
                for i in range(len(gs)):
                    for j in range(i+1, len(gs)):
                        a, b = gs[i], gs[j]
                        if a[1] > 0 and b[1] > 0:
                            key = (S[q], x, S[a[0]], S[b[0]], a[1], b[1])
                            pair[key] += 1
                            if key not in ex: ex[key] = s(u)
for k in sorted(pair): print(k, pair[k], ex[k])
print('done')
