import itertools, sys, numpy as np
from scipy.optimize import linprog
import lpq
N=int(sys.argv[1])
def feats(t):
    L=max([i for i,c in enumerate(t) if c],default=-1)
    u=list(t[:L+1])
    ones=sum(u); R=sum(1 for i in range(len(u)) if u[i]==1 and (i==0 or u[i-1]==0))
    R0=sum(1 for i in range(len(u)) if u[i]==0 and (i==0 or u[i-1]==1))  # 0-runs
    c11=sum(1 for i in range(len(u)-1) if u[i]==1 and u[i+1]==1)
    c00=sum(1 for i in range(len(u)-1) if u[i]==0 and u[i+1]==0)
    return [L, ones, R, R0, c00, c11, u[0] if u else 0]
rows=set()
for n in range(1,N+1):
    for w in itertools.product((0,1),repeat=n):
        if w[-1]==0: continue
        for q in 'BC':
            sn,r=lpq.rounds(q,w)
            for a,b in zip(sn,sn[1:]):
                fa=feats(a); fb=feats(b)
                rows.add(tuple(y-x for x,y in zip(fa,fb)))
rows=list(rows); print(len(rows),'deltas')
A=np.array(rows,dtype=float)
names=['ones','R','R0','00','11','w0']
for mask in itertools.product((0,1),repeat=6):
    idx=[i for i in range(6) if mask[i]]
    if not idx: continue
    sub=A[:,[1+i for i in idx]]
    k=len(idx)
    res=linprog(c=np.zeros(2*k),A_ub=np.hstack([sub,-sub]),b_ub=-A[:,0],bounds=[(0,10)]*(2*k),method='highs')
    if res.status==0:
        a=res.x[:k]-res.x[k:]
        print([names[i] for i in idx],[round(x,3) for x in a])
