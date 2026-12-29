# real call edges of M2 right visits (beta/gamma recursion), parent (q,w) -> child (q',w') at call time
import sys, itertools
sys.setrecursionlimit(100000)
from m2v import strip
DOWN = {('B',0):(0,'C'), ('B',1):(1,'D'), ('C',0):(1,'B')}
UP = {('A',1):(1,'B'), ('C',1):(0,'C'), ('D',0):(1,'A'), ('D',1):(0,'D')}
def V(q, w, edges):
    w = strip(w)
    if not w:
        if q in 'BC': return ('E', None)
        c, u = 0, ()
    else: c, u = w[0], w[1:]
    while True:
        if q=='A' and c==0: return ('H', None)
        if (q,c) in UP:
            c2, r = UP[(q,c)]
            return (r, strip((c2,)+u))
        c2, q2 = DOWN[(q,c)]
        if q2 in 'BC': edges.append(((q,w),(q2,strip(u))))
        r, u2 = V(q2, u, edges)
        if r in 'HE': return (r, None)
        q, c, u = r, c2, u2
