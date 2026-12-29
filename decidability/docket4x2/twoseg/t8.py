# fresh outputs Y (visit q1 on words grows, returns r) vs grow-enabling words for the next sub-visit q2;
# separable by (K-prefix, far-end window j)?
from sim import *
import collections, sys
M = mach('0LA0LB_1RB0RC_0RD---_1LA1RA', 'R')
N = int(sys.argv[1]); K = int(sys.argv[2]); J = int(sys.argv[3])
nxt = {('B','B'): 'C', ('C','B'): 'B', ('D','B'): 'B', ('A','B'): 'C'}   # next sub-visit after a B return, by the visit state... (cell value decides)
words = [u for n in range(0, N+1) for u in wordsR(n, ((0,1),(1,1)), {0,1})]
res = {}
for q in (1,2,3):
    for u in words:
        res[(q,u)] = visit(M, q, u)
def key(w): 
    e = len(w)
    return (w[:K], w[max(K, e-J):] if e > K else None, e - K > J)
Y = collections.defaultdict(set); G = collections.defaultdict(set)
for (q, u), (r, w, mx) in res.items():
    if isinstance(r, int) and len(w) > len(u) and r == 1:
        Y[S[q]].add(w)
for (q, u), (r, w, mx) in res.items():
    if isinstance(r, int) and len(w) > len(u): G[S[q]].add(u)
for q1, q2 in (('B','C'), ('C','B')):
    ky = collections.defaultdict(list)
    for y in Y[q1]: ky[key(y)].append(y)
    clash = [(k, ky[k][0], g) for g in G[q2] if key(g) in ky for k in [key(g)]]
    print(q1, '->', q2, 'fresh', len(Y[q1]), 'grow-enabling', len(G[q2]), 'clashes', len(clash))
    for k, y, g in clash[:6]: print('   fresh', s(y), ' grows', s(g))
