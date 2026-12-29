import sys, itertools, numpy as np, pickle, os
from scipy.optimize import linprog
from calledges import V
N=int(sys.argv[1]); K=int(sys.argv[2])
pats=[p for p in itertools.product((0,1),repeat=K)]
def cnt(u,p):
    k=len(p); return sum(1 for i in range(len(u)-k+1) if tuple(u[i:i+k])==p)
def feats(q,w):
    u=list(w)+[0]*(K-1)   # pad with blanks so patterns at the end count
    return [len(w)]+[cnt(u,p) for p in pats]+[1 if q=='B' else 0]
cache='edges_%d.pkl'%N
if os.path.exists(cache): E=pickle.load(open(cache,'rb'))
else:
    E=set()
    for n in range(1,N+1):
      for w in itertools.product((0,1),repeat=n):
        if w[-1]==0: continue
        for q in 'BC':
          e=[]; r=V(q,w,e)
          for (pq,pw),(cq,cw) in e:
            if cw: E.add(((pq,pw),(cq,cw)))
    pickle.dump(E,open(cache,'wb'))
rows=set(tuple(b-a for a,b in zip(feats(*p),feats(*c))) for p,c in E)
rows=list(rows); print(len(E),'edges',len(rows),'deltas')
nf=len(rows[0]); A=np.array(rows,dtype=float)
# minimize sum |a| style: a = ap - an
c=np.ones(2*nf); A2=np.hstack([A,-A])
res=linprog(c=c,A_ub=A2,b_ub=-np.ones(len(rows)),bounds=[(0,None)]*(2*nf),method='highs')
print(res.status,res.message)
names=['len']+[''.join(map(str,p)) for p in pats]+['isB']
if res.status==0:
    a=res.x[:nf]-res.x[nf:]
    for nm,x in zip(names,a):
        if abs(x)>1e-9: print(nm,round(x,4))
