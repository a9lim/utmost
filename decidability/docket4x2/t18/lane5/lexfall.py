# T17: between consecutive canonical configurations the whole tape falls at its first difference
import random, sys
from m17 import T
def canon_tapes(tape,pos,q,fuel=20000):
    t=dict(enumerate(tape)); prev=[]; out=[]
    for step in range(fuel):
        s=t.get(pos,0)
        if q==2 and s==1 and len(prev)>=8 and prev[-8][0]==0 and prev[-8][2]==1 and prev[-7][0]==1 and prev[-7][2]==0 and prev[-6][0]==2 and prev[-6][2]==1:
            out.append((dict(t),pos))
        a=T[(q,s)]
        if a is None: return out
        prev.append((q,pos,s)); w,d,q2=a; t[pos]=w; pos+=d; q=q2
        if abs(pos)>5000: return out
    return out
random.seed(int(sys.argv[1])); bad=0; tot=0
for _ in range(int(sys.argv[2])):
    n=random.randint(4,40); tape=[random.randint(0,1) for _ in range(n)]
    seq=canon_tapes(tape,random.randint(0,n-1),random.randint(0,3))
    for (t1,p1),(t2,p2) in zip(seq,seq[1:]):
        lo=min(list(t1)+list(t2)); hi=max(list(t1)+list(t2))
        d=next((i for i in range(lo,hi+1) if t1.get(i,0)!=t2.get(i,0)),None)
        tot+=1
        if d is None or not (t1.get(d,0)==1 and t2.get(d,0)==0): bad+=1
print('pairs',tot,'bad',bad)
