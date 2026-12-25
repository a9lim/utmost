"""Is there a potential for the rounds of `1LB1LA---_2LA0RB1RB` whose cell
weights depend on the left context only?

    python3 leftpot.py m

Weights of (the last m cells to the left, value), blank cells weightless.
A round is  P x 0 T  ->  P (x-1) 0 T' 1  for any P, x in {1, 2} and T a
string of `1` and `00` (T' has 0 for 1 and 10 for 00), so the old and the
new word are two runs of the window automaton that differ from the turn
on, and "every round lowers the potential by at least 1" is a
shortest-path condition on pairs of windows: an exact linear program.
It has no solution for m = 1 .. 5. See ../targets/2x3-docket.md for why a
level of a rank has to be of this kind.
"""
import sys, itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
m=int(sys.argv[1])
def d(s,y): return (s+(y,))[-m:]
zero=(0,)*m
states=list(itertools.product(range(3),repeat=m))
wi={(s,y):i for i,(s,y) in enumerate((s,y) for s in states for y in range(3))}
# reachable pairs
pairs={}; todo=[]
def pid(p):
    if p not in pairs: pairs[p]=len(pairs); todo.append(p)
    return pairs[p]
starts=[]
for q in states:
    for x in (1,2):
        p=(d(d(q,x),0), d(d(q,x-1),0)); pid(p); starts.append((q,x,p))
edges=[]
while todo:
    p=todo.pop(); so,sn=p
    p1=(d(so,1),d(sn,0)); pid(p1); edges.append((p,'1',p1))
    p2=(d(d(so,0),0),d(d(sn,1),0)); pid(p2); edges.append((p,'00',p2))
nw=len(wi); nv=nw+len(pairs)
rows=lil_matrix((len(starts)+len(edges)+len(pairs),nv)); rhs=[]; r=0
def add(coefs,c):
    global r
    for k,v in coefs: rows[r,k]+=v
    rhs.append(c); r+=1
for q,x,p in starts:
    # -(old-new) - h <= -1
    add([(wi[(q,x)],-1),(wi[(d(q,x),0)],-1),(wi[(q,x-1)],1),(wi[(d(q,x-1),0)],1),(nw+pairs[p],-1)],-1)
for p,t,p2 in edges:
    so,sn=p
    if t=='1':
        add([(nw+pairs[p],1),(nw+pairs[p2],-1),(wi[(so,1)],-1),(wi[(sn,0)],1)],0)
    else:
        add([(nw+pairs[p],1),(nw+pairs[p2],-1),(wi[(so,0)],-1),(wi[(d(so,0),0)],-1),(wi[(sn,1)],1),(wi[(d(sn,1),0)],1)],0)
for p,i in pairs.items():
    add([(nw+i,1),(wi[(p[1],1)],1)],0)
bounds=[(0,None)]*nw+[(None,None)]*len(pairs)
bounds[wi[(zero,0)]]=(0,0)
c=np.zeros(nv); c[:nw]=1
res=linprog(c,A_ub=rows.tocsr()[:r],b_ub=np.array(rhs),bounds=bounds,method='highs')
print('m',m,'pairs',len(pairs),'rows',r,'status',res.status,res.message[:50])
if res.status==0:
    print('max weight',max(res.x[:nw]))
