import os as _os, sys as _sys
_sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', 'gliders3'))
# search for translated cyclers of T20's macro system: E starts F + [S], S symbolic (bumped, never read)
import random, sys
from t20stk import step
S0=10**7
def search(F, R0, maxturns=200000):
    L=list(F)+[S0]; R=list(R0)
    seen={}
    n=0
    while n<maxturns:
        if R==[] and L[:2]==[1,4]: return 'cyc',n
        m=0
        while m<len(L) and L[m]==1: m+=1
        if m<len(L) and L[m]>=S0: return 'S',n
        if R==[] or R==[0]:
            key=(tuple(L[:-1]),tuple(R))
            if L[-1]>=S0 and key in seen:
                return ('CYCLE', n, seen[key], L[-1]-S0, key)
            if L[-1]>=S0: seen[key]=(n, L[-1]-S0)
        r=step(L,R)
        if r[0]!='T': return r[0],n
        L,R=r[1],r[2]; n+=1
    return 'limit',n
rnd=random.Random(int(sys.argv[1]))
import collections
c=collections.Counter()
for it in range(int(sys.argv[2])):
    w=rnd.randint(10,int(sys.argv[3]))
    F=[]; tot=0
    while tot<w:
        v=rnd.choice([1,1,1,2,3,4,5,6,7,8,rnd.randint(1,30)])
        F.append(v); tot+=v+1
    if rnd.random()<0.5: res=search([1]+F,[])
    else: res=search(F,[0])
    c[res[0]]+=1
    if res[0] in ('CYCLE','limit'): print(res, F)
print(c)
