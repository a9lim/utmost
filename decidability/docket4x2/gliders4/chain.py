import os as _os, sys as _sys
_sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', 'gliders3'))
import sys
from t20stk import step
S0=10**6
def events(L,R,limit=10**5):
    out=[]; n=0
    first=True
    while n<limit:
        isE = R==[] or R==[0]
        if isE: out.append((n,list(L),list(R)))
        if R==[] and L[:2]==[1,4]: out.append(('cyc',)); return out
        m=0
        while m<len(L) and L[m]==1: m+=1
        if m<len(L) and L[m]>=S0: out.append(('S',)); return out
        r=step(L,R)
        if r[0]!='T': out.append((r[0],)); return out
        L,R=r[1],r[2]; n+=1
    return out
def fmt(L):
    return ' '.join('S' if v>=S0 else str(v) for v in L)
L=eval(sys.argv[1]); R=eval(sys.argv[2])
for e in events(L+[S0],R):
    if len(e)==1: print(e[0])
    else: print(e[0], e[2], fmt(e[1]))
