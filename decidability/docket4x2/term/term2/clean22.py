# Check the clean visit map of #22 against simulation on every gap list (first gap >= 1).
import sys
from itertools import product
from vmap import parse, run_visit
tm=parse('1LA0LB_0LC---_1LA0RD_0RD1RC')
def gaps(w):
    g=[]; c=0
    for x in w[1:]:
        if x=='1': g.append(c); c=0
        else: c+=1
    return g, c
def predict(g):
    out=[]
    for i,x in enumerate(g):
        if x==1:
            rest=g[i+1:]
            return out+([rest[0]+3]+rest[1:] if rest else [])
        if x%2==0: return None      # non-clean
        k=(x-1)//2
        out+= [3]+[1]*(k-1)
    return None                     # no turn: left cycler
K,V=int(sys.argv[1]),int(sys.argv[2])
ok=bad=nc=0
for k in range(1,K+1):
    for g in product(range(V+1),repeat=k):
        if g[0]<1: continue
        p=predict(list(g))
        if p is None: nc+=1; continue
        w='1'+''.join('0'*x+'1' for x in g)
        r,t=run_visit(tm,'R',2,'',w,200000)
        if r in('HALT','OUT') or not r: bad+=1; print('settle',g,r); continue
        gg,c=gaps(r)
        if gg==p: ok+=1
        else: bad+=1; print('diff',g,gg,p)
print('clean ok',ok,'bad',bad,'non-clean/no-turn',nc)
