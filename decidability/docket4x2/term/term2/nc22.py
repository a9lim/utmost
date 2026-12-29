import sys
# nc22.py K V: #22 visits with an even gap before the first gap 1 (non-clean) that return to a visit.
from itertools import product
from vmap import parse, run_visit
def gaps(w):
    g=[]; c=0
    for x in w[1:]:
        if x=='1': g.append(c); c=0
        else: c+=1
    return g, c
tm=parse('1LA0LB_0LC---_1LA0RD_0RD1RC')
K=int(sys.argv[1]); V=int(sys.argv[2])
def clean(g):
    for i,x in enumerate(g):
        if x==1: return True
        if x%2==0: return False
    return None
import collections
cnt=collections.Counter()
for k in range(1,K+1):
    for g in product(range(V+1),repeat=k):
        if g[0]<1 or clean(g) is not False: continue
        w='1'+''.join('0'*x+'1' for x in g)
        r,t=run_visit(tm,'R',2,'',w,200000)
        if r in('HALT','OUT') or not r:
            cnt[r]+=1; continue
        gg,c=gaps(r)
        print(list(g),'->',gg,('+0^%d'%c if c else ''),t)
print(cnt)
