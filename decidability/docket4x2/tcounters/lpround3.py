import itertools, sys, numpy as np
from scipy.optimize import linprog
import lpq
N=int(sys.argv[1])
def feats(t):
    L=max([i for i,c in enumerate(t) if c],default=-1)
    u=list(t[:L+1])
    ones=sum(u); R=sum(1 for i in range(len(u)) if u[i]==1 and (i==0 or u[i-1]==0))
    return [L, ones, R, u[0] if u else 0]
rows=set()
for n in range(1,N+1):
    for w in itertools.product((0,1),repeat=n):
        if w[-1]==0: continue
        for q in 'BC':
            sn,r=lpq.rounds(q,w)
            for a,b in zip(sn,sn[1:]):
                fa=feats(a); fb=feats(b)
                rows.add(tuple(y-x for x,y in zip(fa,fb)))
rows=sorted(rows); print(len(rows),'deltas')
for r in rows: print(r)
