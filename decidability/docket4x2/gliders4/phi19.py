import os as _os, sys as _sys
_sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', 'gliders3'))
import sys
from t19stk import turn
from rl import rl
S0=10**6
def to_next_E(L,R):
    n=0
    while True:
        if R==[] and L[:2]==[1,3]: return 'cyc',L,R,n
        m=0
        while m<len(L) and L[m]==1: m+=1
        if m<len(L) and L[m]>=S0: return 'S',L,R,n
        r=turn(L,R)
        if r[0]!='T': return r[0],L,R,n
        L,R=r[1],r[2]; n+=1
        if R==[]: return 'E',L,R,n
if __name__=='__main__':
    L=eval(sys.argv[1])+[S0]; R=[]
    print('start',rl(L))
    while True:
        k,L,R,n=to_next_E(L,R)
        print(' ',k,n,R,rl(L))
        if k!='E': break
