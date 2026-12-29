import itertools, random
from t26F import F, HALT, cells
def strip3(g):
    k=0
    while g and g[0]==3: g=g[1:]; k+=1
    return g,k
def Phi(r):
    # active map: g = 1 :: 3^k ++ r  ->  1 :: 3^k ++ F(0, 1::r) ; new active = strip3(F(0,1::r))
    out=F(0,[1]+r)
    if out==HALT: return HALT
    return strip3(out)[0]
# enumerate r with gaps up to G, length up to n, not starting with 3
seen={}
cyc=set()
def orbit(r,maxb=200):
    path=[tuple(r)]
    for _ in range(maxb):
        r=Phi(list(r))
        if r==HALT: return 'halt',path
        t=tuple(r)
        if t in path: return 'cycle',path[path.index(t):]
        path.append(t)
    return 'long',path
from collections import Counter
C=Counter(); cycles=Counter(); maxlen=0; worst=None
for n in range(0,7):
    for r in itertools.product(range(0,6),repeat=n):
        if r and r[0]==3: continue
        o,p=orbit(list(r))
        C[o]+=1
        if o=='cycle': cycles[min(p)]+=1
        if len(p)>maxlen: maxlen=len(p); worst=(r,o)
print(C, 'max orbit', maxlen, worst)
for c,v in cycles.most_common(): print(c,v)
