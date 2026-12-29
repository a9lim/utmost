# search for mu = L + sum a_j f_j (any sign) non-increasing over rounds, f = counts of 2/3-patterns in t[0..L+1]
import itertools, sys, numpy as np
from scipy.optimize import linprog
from lpq import rounds
N=int(sys.argv[1]); K=int(sys.argv[2])
pats=[p for k in range(2,K+1) for p in itertools.product((0,1),repeat=k)]
def feats(t):
    L=max([i for i,c in enumerate(t) if c],default=-1)
    u=list(t[:L+1])+[0]*(K-1)
    f=[L, sum(u)]
    for p in pats:
        k=len(p); f.append(sum(1 for i in range(L+1) if tuple(u[i:i+k])==p))
    return f
rows=set()
for n in range(1,N+1):
    for w in itertools.product((0,1),repeat=n):
        if w[-1]==0: continue
        for q in 'BC':
            sn,r=rounds(q,w)
            for a,b in zip(sn,sn[1:]):
                fa=feats(a); fb=feats(b)
                rows.add(tuple(y-x for x,y in zip(fa,fb)))
rows=list(rows); print(len(rows),'deltas')
nf=len(rows[0]); A=np.array(rows,dtype=float)
# mu = 1*L + sum a_j f_j ; constraint dL + A[:,1:] a <= 0
c=np.ones(2*(nf-1)); A2=np.hstack([A[:,1:],-A[:,1:]])
res=linprog(c=c,A_ub=A2,b_ub=-A[:,0],bounds=[(0,None)]*(2*(nf-1)),method='highs')
print(res.status,res.message)
names=['ones']+[''.join(map(str,p)) for p in pats]
if res.status==0:
    a=res.x[:nf-1]-res.x[nf-1:]
    for nm,x in zip(names,a):
        if abs(x)>1e-9: print(nm,round(x,4))
