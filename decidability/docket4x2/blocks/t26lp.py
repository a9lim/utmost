import itertools, numpy as np
from scipy.optimize import linprog
from t26phi import Phi, HALT
from t26F import cells
def feats(r):
    r=list(r)
    f=[cells(r), len(r)]
    h=r[0] if r else -1
    f+= [h==0, h==1, h==2, h>=4, (r[1] if len(r)>1 else -1)==0, (r[1] if len(r)>1 else -1)==1, (r[1] if len(r)>1 else -1)==2]
    return np.array(f,dtype=float)
base={(),(1,),(2,)}
rows=[]; pos=[]
for n in range(0,7):
    for r in itertools.product(range(0,7),repeat=n):
        if r and r[0]==3: continue
        if r in base: continue
        p=Phi(list(r))
        if p==HALT: continue
        rows.append(feats(p)-feats(r))
        pos.append(feats(r))
A=np.array(rows); nf=A.shape[1]
# mu(Phi r) - mu(r) <= -1 ; mu(r) >= 0
A_ub=np.vstack([A, -np.array(pos)]); b_ub=np.concatenate([-np.ones(len(rows)), np.zeros(len(pos))])
res=linprog(np.array([1,1]+[0]*(nf-2)), A_ub=A_ub, b_ub=b_ub, bounds=[(0,None),(0,None)]+[(-30,30)]*(nf-2), method="highs")
print(len(rows), res.status, res.message); print(np.round(res.x,3) if res.status==0 else '')
