import itertools, collections, sys
import numpy as np
from scipy.optimize import linprog
from extev import events
K=int(sys.argv[1]); Lmax=int(sys.argv[2])
pairs=[]
for L in range(1,Lmax+1):
  for bits in itertools.product([0,1],repeat=L):
    if bits[0]==0 or bits[-1]==0: continue
    c={i:b for i,b in enumerate(bits)}
    for mode in 'AC':
      for p in range(-1,L+1):
        res,ev=events(c,mode,p)
        Ls=[cc for k,pp,cc in ev if k=='L']
        R=L+12
        def feat(cc):
            o=[i for i in cc if cc[i]]; m=min(o)
            w=tuple(cc.get(i,0) for i in range(m,R+1))
            f=collections.Counter()
            for k in range(1,K+1):
                for i in range(len(w)-k+1): f[w[i:i+k]]+=1
            return f
        for a,b in zip(Ls,Ls[1:]): pairs.append((feat(a),feat(b)))
keys=sorted(set(k for a,b in pairs for k in list(a)+list(b)),key=lambda t:(len(t),t))
idx={k:i for i,k in enumerate(keys)}
diffs=set()
for a,b in pairs:
    v=[0]*len(keys)
    for k in keys: v[idx[k]]=b[k]-a[k]
    diffs.add(tuple(v))
diffs=list(diffs)
print(len(pairs),'pairs',len(diffs),'distinct diffs',len(keys),'features')
A=np.array(diffs,dtype=float); bvec=-np.ones(len(diffs))
res=linprog(np.zeros(len(keys)),A_ub=A,b_ub=bvec,bounds=[(0,50)]*len(keys),method='highs')
print(res.status,res.message)
if res.status==0:
    for k,x in zip(keys,res.x):
        if abs(x)>1e-7: print(''.join(map(str,k)),round(x,3))
