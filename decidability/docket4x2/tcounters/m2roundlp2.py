import sys, random
import numpy as np
from scipy.optimize import linprog
from m2mac import visit
from m2mutest import gen
A=int(sys.argv[1]); NW=int(sys.argv[2]); LEN=int(sys.argv[3]); seed=int(sys.argv[4])
# features: zero runs of length 1..A (A = A or more), one runs 1..A, last zero run 1..A, last one run 1..A
NF=4*A
def feats(t):
    t=[1 if c=='1' else 0 for c in t]
    while t and t[-1]==0: t.pop()
    v=np.zeros(NF); runs=[]
    i=0; n=len(t)
    while i<n:
        b=t[i]; j=i
        while j<n and t[j]==b: j+=1
        runs.append((b,j-i)); i=j
    for k,(b,l) in enumerate(runs):
        l2=min(l,A)-1
        v[(0 if b==0 else A)+l2]+=1
    if len(runs)>=2:
        b,l=runs[-2]; v[2*A+min(l,A)-1]+=1
    b,l=runs[-1]; v[3*A+min(l,A)-1]+=1
    return v
rng=random.Random(seed); rows=[]
for _ in range(NW):
    x=gen(rng,rng.randint(LEN//2,LEN)); w=(0,0)+tuple(x)
    r,t,log=visit('B',w,True)
    prev=feats(''.join('1' if c else '.' for c in w)); pl=len(w)
    for (s,ti,gr,d,tape) in log:
        cur=feats(tape); L=len(tape)
        rows.append(np.concatenate([[L-pl],cur-prev])); prev=cur; pl=L
M=np.unique(np.array(rows),axis=0)
print('rounds',len(rows),'distinct',len(M))
# Phi = f + w.feat ; nonincreasing: M[:,0] + M[:,1:].w <= 0 ; weights: runs >= -(1-eps)*len (approx: use -0.9*min(l,A) for runs) ; boundary free in [-5,5]
lo=[]
for k in range(NF):
    if k<2*A: lo.append((-0.9*((k%A)+1), None))
    else: lo.append((-5,5))
res=linprog(np.zeros(NF),A_ub=M[:,1:],b_ub=-M[:,0],bounds=lo,method='highs')
print(res.status,res.message[:60])
if res.status==0: print(np.round(res.x,3))
