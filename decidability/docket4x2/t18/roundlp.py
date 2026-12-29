import itertools, collections, sys, random
import numpy as np
from scipy.optimize import linprog
from canon import canon_run
K=int(sys.argv[1]); Lmax=int(sys.argv[2]); split=sys.argv[3]=='split'
def feat(u,cc):
    o=[i for i in cc if cc[i]]; m=min(o); r=max(o)
    lo=m-(K-1); hi=r+(K-1)
    f=collections.Counter()
    for k in range(1,K+1):
        for i in range(lo,hi-k+2):
            w=tuple(cc.get(j,0) for j in range(i,i+k))
            if w==(0,)*k and (i+k-1<m or i>r): continue
            if split:
                reg='L' if i+k-1<u else ('R' if i>u else 'H%d'%(u-i))
                f[(reg,w)]+=1
            else: f[w]+=1
    return f,m,r
rows=[]
def add_run(c,mode,p):
    ev,res=canon_run(c,mode,p)
    fs=[feat(u,cc) for u,cc in ev]
    for (fa,ma,ra),(fb,mb,rb) in zip(fs,fs[1:]):
        g=1 if (mb<ma or rb>ra) else 0
        rows.append((fa,fb,g))
for L in range(1,Lmax+1):
  for bits in itertools.product([0,1],repeat=L):
    if bits[0]==0 or bits[-1]==0: continue
    c={i:b for i,b in enumerate(bits)}
    for mode in 'AC':
      for p in range(-1,L+1): add_run(c,mode,p)
keys=sorted(set(k for a,b,g in rows for k in list(a)+list(b)),key=str)
idx={k:i for i,k in enumerate(keys)}
D=set()
for a,b,g in rows:
    v=[0]*len(keys)
    for k in set(a)|set(b): v[idx[k]]=b[k]-a[k]
    D.add((tuple(v),g))
D=list(D)
print(len(rows),'rounds',len(D),'distinct',len(keys),'features', sum(g for v,g in D),'growth diffs')
A=np.array([v for v,g in D],dtype=float); bvec=np.array([-g for v,g in D],dtype=float)
res=linprog(np.ones(len(keys)),A_ub=A,b_ub=bvec,bounds=[(0,None)]*len(keys),method='highs')
print(res.status,res.message)
if res.status==0:
    for k,x in zip(keys,res.x):
        if abs(x)>1e-7: print(k,round(x,4))
