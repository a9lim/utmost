import os as _os, sys as _sys
_sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', 'gliders3'))
import random, sys
from t20stk import step
S0=10**6
def to_next_E(L,R):
    n=0
    while True:
        if R==[] and L[:2]==[1,4]: return 'cyc',L,R,n
        m=0
        while m<len(L) and L[m]==1: m+=1
        if m<len(L) and L[m]>=S0: return 'S',L,R,n
        r=step(L,R)
        if r[0]!='T': return r[0],L,R,n
        L,R=r[1],r[2]; n+=1
        if R==[] or R==[0]: return 'E',L,R,n
def fmt(L): return ' '.join('S' if v>=S0 else str(v) for v in L)
if __name__=='__main__':
    L=eval(sys.argv[1])+[S0]; R=eval(sys.argv[2])
    while True:
        k,L,R,n=to_next_E(L,R)
        print(k,n,R,fmt(L))
        if k!='E': break
