import sys
import numpy as np
from scipy.optimize import linprog
exec(open('f13c.py').read().split('Nmax=int')[0])
Nmax=int(sys.argv[1]); C=int(sys.argv[2]); LCAP=int(sys.argv[3]); K=int(sys.argv[4])
pairs=set(); L={''}
for n in range(1,Nmax+1):
    cap=C+(Nmax-n); nl=set()
    for s in L:
        for a in ['zpphd','ppphdh']:
            out=N(s+a,cap)
            for t in out: pairs.add((s,t))
            nl|=out
    L=nl
def feats(s):
    f={}
    x='^'+s+'$'
    for k in range(1,K+1):
        for i in range(len(x)-k+1):
            g=x[i:i+k]
            if g in ('^','$'): continue
            f[g]=f.get(g,0)+1
    return f
idx={}
rows=[]
for s,t in pairs:
    fs,ft=feats(s),feats(t)
    d={}
    for g,c in ft.items(): d[g]=d.get(g,0)+c
    for g,c in fs.items(): d[g]=d.get(g,0)-c
    rows.append(d)
    for g in d: idx.setdefault(g,len(idx))
A=np.zeros((len(rows),len(idx)))
for r,d in enumerate(rows):
    for g,c in d.items(): A[r,idx[g]]=c
# Phi(t)-Phi(s)>=1  ->  -A w <= -1 ; weights of features made only of 'u' fixed 0; weights >= -B
bounds=[]
for g in idx:
    core=g.strip('^$')
    if set(core)<= {'u'}: bounds.append((0,0))
    else: bounds.append((-50,50))
res=linprog(np.zeros(len(idx)),A_ub=-A,b_ub=-np.ones(len(rows)),bounds=bounds,method='highs')
print('pairs',len(pairs),'feats',len(idx),'status',res.status,res.message[:40])
if res.status==0:
    w={g:round(res.x[i],3) for g,i in idx.items() if abs(res.x[i])>1e-9}
    print(sorted(w.items(),key=lambda x:-abs(x[1]))[:40])
