import sys, random, collections; sys.path.insert(0,'.')
import numpy as np
from scipy.optimize import linprog
from cmap import cseq, runs
def cls(r):
    return r if r<=14 else 15+(r%4)
NC=19
def feat(w, mode):
    rs=runs(w)
    f=collections.Counter()
    fo=None
    for i,r in enumerate(rs):
        if r%2 and fo is None: fo=i
    for i,r in enumerate(rs):
        if mode=='plain': pos=0
        elif mode=='ends': pos=('F' if i==0 else '')+('L' if i==len(rs)-1 else '')
        elif mode=='pos': pos=(0 if (fo is None or i<fo) else (1 if i==fo else 2), 'F' if i==0 else '', 'L' if i==len(rs)-1 else '')
        else: pos=(0 if (fo is None or i<fo) else (1 if i==fo else 2), 'F' if i==0 else '')
        f[(pos,cls(r))]+=1
    f['one']=1
    return f
random.seed(17); pairs=[]; words=set()
for t in range(int(sys.argv[1])):
    n=random.randint(3,int(sys.argv[2])); w=''.join(random.choice('01') for _ in range(n))
    for s in ['B:[0]'+w,'C:[0]1'+w]:
        cs=cseq(s)
        vs=[c[1:] for c in cs if c not in('HALT','CLOSED','FUEL') and c.startswith('1')]
        for a,b in zip(vs,vs[1:]): pairs.append((a,b)); words.add(a); words.add(b)
pairs=list(set(pairs)); print(len(pairs),'pairs',len(words),'words')
mode=sys.argv[3]
keys=sorted(set(k for w in words for k in feat(w,mode)),key=str)
idx={k:i for i,k in enumerate(keys)}
def vec(w):
    v=np.zeros(len(keys)); 
    for k,c in feat(w,mode).items(): v[idx[k]]=c
    return v
A=[];b=[]
for x,y in pairs:
    A.append(vec(y)-vec(x)); b.append(-1)   # mu(y)-mu(x) <= -1
for w in words:
    A.append(-vec(w)); b.append(0)          # mu(w)>=0
c=np.ones(len(keys))*1.0
res=linprog(c,A_ub=np.array(A),b_ub=np.array(b),bounds=[(0,float(sys.argv[4]) if len(sys.argv)>4 else 1000)]*len(keys),method='highs')
print(res.status, res.message)
if res.status==0:
    for k,v in zip(keys,res.x):
        if abs(v)>1e-9: print(k, round(v,3))
