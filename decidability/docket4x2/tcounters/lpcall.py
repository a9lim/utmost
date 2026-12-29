import sys, itertools, numpy as np
from scipy.optimize import linprog
from calledges import V
from m2v import strip
N=int(sys.argv[1]); K=int(sys.argv[2])
pats=[p for k in range(1,K+1) for p in itertools.product((0,1),repeat=k)]
def feats(q,w):
    u=list(w)
    f=[len(u)]
    for p in pats:
        k=len(p); f.append(sum(1 for i in range(len(u)-k+1) if tuple(u[i:i+k])==p))
    f.append(1 if q=='B' else 0)
    return f
rows=set()
for n in range(1,N+1):
  for w in itertools.product((0,1),repeat=n):
    if w[-1]==0: continue
    for q in 'BC':
      e=[]; r=V(q,w,e)
      if r[0]=='E': 
        # only use edges of returning visits? keep all edges whose child returned... keep all
        pass
      for (pq,pw),(cq,cw) in e:
        if not cw: continue
        rows.add(tuple(b-a for a,b in zip(feats(pq,pw),feats(cq,cw))))
rows=list(rows); print(len(rows),'edges deltas')
nf=len(rows[0])
A=np.array(rows,dtype=float)
# want A a <= -1 (strict decrease by >= 1), a free sign but bounded
res=linprog(c=np.zeros(nf),A_ub=A,b_ub=-np.ones(len(rows)),bounds=[(-100,100)]*nf,method='highs')
print(res.status,res.message)
names=['len']+[''.join(map(str,p)) for p in pats]+['isB']
if res.status==0:
    for nm,a in zip(names,res.x):
        if abs(a)>1e-9: print(nm,round(a,4))
