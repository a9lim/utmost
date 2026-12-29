"""Search for a local-window potential Phi, nonincreasing at every step, falling at exempt visits.
Phi = sum_{i != pos} f[side(i)][window(i)] + g[q][window(pos)], windows of radius r."""
import sys, random, itertools, collections; sys.path.insert(0,'.')
import numpy as np, scipy.sparse as sps
from scipy.optimize import linprog
from tm import parse, Pat, cfg
M=sys.argv[1]; r=int(sys.argv[2]); ntr=int(sys.argv[3]); maxn=int(sys.argv[4])
closed=[Pat(p) for p in sys.argv[5].split(',')]; ex=[Pat(p) for p in sys.argv[6].split(',')]
mode=sys.argv[7] if len(sys.argv)>7 else 'sample'
T=parse(M)
def key_of(q,tape,pos,R):
    return (q,tuple(tape.get(i,0) for i in range(pos-R,pos+R+1)))
R=2*r+2
def phi_terms(q,loc,pos0):
    # loc: tuple of cells at positions pos0-R..pos0+R ; head at pos0 (index R)
    terms=collections.Counter()
    for j in range(r+1, len(loc)-r-1):
        w=loc[j-r:j+r+1]
        if j==R: terms[('g',q,w)]+=1
        else: terms[('f','L' if j<R else 'R',w)]+=1
    return terms
def local_constraint(q,loc):
    s=loc[R]; a=T[q,s]
    if a is None: return None
    wr,d,nq=a
    loc2=list(loc); loc2[R]=wr
    # after the step the head is at R+d; recentre by shifting one cell (pad with unknown? we keep same window range)
    before=phi_terms(q,loc,R)
    # after: compute terms for the same cell range, head at R+d
    after=collections.Counter()
    loc2=tuple(loc2)
    for j in range(r+1,len(loc2)-r-1):
        w=loc2[j-r:j+r+1]
        if j==R+d: after[('g',nq,w)]+=1
        else: after[('f','L' if j<R+d else 'R',w)]+=1
    diff=collections.Counter(after); diff.subtract(before)
    return {k:v for k,v in diff.items() if v}
keys=set(); exkeys=set()
if mode=='sample':
    random.seed(1)
    for t in range(ntr):
        n=random.randint(2,maxn); w=''.join(random.choice('01') for _ in range(n))
        for st in ['B:[0]'+w, 'D:'+w+'10101[0]']:
            q=ord(st[0])-65; rest=st[2:]; l,rr=rest.split('['); h,rr=rr.split(']')
            tape={}
            for i,c in enumerate(l): tape[i-len(l)]=int(c)
            tape[0]=int(h)
            for i,c in enumerate(rr): tape[i+1]=int(c)
            pos=0
            for step in range(20000):
                L,s,Rr=cfg(tape,pos)
                if any(p.match(q,L,s,Rr) for p in closed): break
                a=T[q,s]
                if a is None: break
                k=key_of(q,tape,pos,R)
                keys.add(k)
                if any(p.match(q,L,s,Rr) for p in ex): exkeys.add(k)
                wr,d,nq=a; tape[pos]=wr; pos+=d; q=nq
else:
    for q in range(4):
        for loc in itertools.product((0,1),repeat=2*R+1):
            keys.add((q,loc))
print(len(keys),'local situations',len(exkeys),'exempt')
cons=[]
for k in keys:
    c=local_constraint(*k)
    if c is None: continue
    cons.append((c, 1 if k in exkeys else 0))
var={}
for c,_ in cons:
    for v in c: var.setdefault(v,len(var))
print(len(var),'variables',len(cons),'constraints')
rows=[];cols=[];vals=[];b=[]
for i,(c,dl) in enumerate(cons):
    for v,x in c.items(): rows.append(i); cols.append(var[v]); vals.append(x)
    b.append(-dl)
A=sps.csr_matrix((vals,(rows,cols)),shape=(len(cons),len(var)))
bounds=[]
for v,i in sorted(var.items(),key=lambda z:z[1]):
    if v[0]=='f' and all(x==0 for x in v[2]): bounds.append((0,0))
    else: bounds.append((0,None))
cobj=np.ones(len(var))
res=linprog(cobj,A_ub=A,b_ub=np.array(b,dtype=float),bounds=bounds,method='highs')
print(res.status,res.message)
if res.status==0:
    nz=[(v,res.x[i]) for v,i in var.items() if res.x[i]>1e-7]
    print(len(nz),'nonzero')
    for v,x in sorted(nz,key=lambda z:-z[1])[:40]: print(v,round(x,3))
