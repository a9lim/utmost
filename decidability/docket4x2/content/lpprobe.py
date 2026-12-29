"""LP probe: is there a potential, linear in k-gram counts of each half-tape (and head
indicators, and near-head windows), non-increasing on every sampled step and falling at
every turn?"""
import sys, random, itertools, collections
import numpy as np
from scipy.optimize import linprog
from sim import parse, S
spec=sys.argv[1]; T=parse(spec); m=len(spec.split('_'))
K=int(sys.argv[2]) if len(sys.argv)>2 else 2   # k-gram length
WIN=int(sys.argv[3]) if len(sys.argv)>3 else 2 # near-head window
random.seed(7)
def feats(q,pos,tape):
    nz=[i for i,v in tape.items() if v]
    lo=min(nz+[pos]); hi=max(nz+[pos])
    L=[tape.get(i,0) for i in range(pos-1,lo-1,-1)]  # near first
    R=[tape.get(i,0) for i in range(pos+1,hi+1)]
    f=collections.Counter()
    f[('h',q,tape.get(pos,0))]+=1
    for side,w in (('L',L),('R',R)):
        f[(side,'len')]+=len(w)
        for k in range(1,K+1):
            for i in range(len(w)-k+1):
                f[(side,k,tuple(w[i:i+k]))]+=1
        win=tuple(w[:WIN])+('$',)*(WIN-len(w[:WIN]))
        f[(side,'win',q,win)]+=1
    return f
steps=[]
def run(q,tape,pos,maxs):
    last=None
    prev=feats(q,pos,tape)
    for t in range(maxs):
        x=tape.get(pos,0); a=T[(q,x)]
        if a is None: return
        w,d,q2=a; tape[pos]=w; pos+=d; q=q2
        nz=[i for i,v in tape.items() if v]
        if not nz or pos>max(nz) or pos<min(nz): return   # assume escape = closed set (rough)
        cur=feats(q,pos,tape)
        turn = last is not None and d!=last
        steps.append((prev,cur,turn)); prev=cur; last=d
for it in range(int(sys.argv[4]) if len(sys.argv)>4 else 300):
    n=random.randint(4,16); tape={i:random.randint(0,1) for i in range(n)}
    run(random.randrange(m),tape,random.randrange(n),3000)
keys=sorted({k for a,b,_ in steps for k in list(a)+list(b)},key=str); ix={k:i for i,k in enumerate(keys)}
A=[];b=[]
rows=collections.OrderedDict()
for a,c,turn in steps:
    row=[0]*len(keys)
    for k,v in c.items(): row[ix[k]]+=v
    for k,v in a.items(): row[ix[k]]-=v
    key=(tuple(row),turn)
    rows[key]=1
print('steps',len(steps),'distinct',len(rows),'features',len(keys))
A=np.array([r for r,t in rows]); bb=np.array([-1.0 if t else 0.0 for r,t in rows])
res=linprog(np.zeros(len(keys)),A_ub=A,b_ub=bb,bounds=[(-50,50)]*len(keys),method='highs')
print('turn-strict potential:',res.status, res.message[:60])
# max number of strict: maximize sum of slack s_i in [0,1]: A x + s <= 0
n=len(rows); nf=len(keys)
A2=np.hstack([A,np.eye(n)]); c2=np.concatenate([np.zeros(nf),-np.ones(n)])
res2=linprog(c2,A_ub=A2,b_ub=np.zeros(n),bounds=[(-50,50)]*nf+[(0,1)]*n,method='highs')
s=res2.x[nf:]; strict=[(r,t) for (r,t),v in zip(rows,s) if v>0.5]
print('max strict rows', len(strict),'of',n, ' turns strict', sum(1 for r,t in strict if t), 'of', sum(1 for r,t in rows if t))
x=res2.x[:nf]
for k,v in sorted(zip(keys,x),key=lambda kv:-abs(kv[1]))[:25]:
    if abs(v)>1e-6: print('  %8.3f %s'%(v,k))
