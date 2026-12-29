"""Test E_t + 2 m_t, m_t = least left-turn cell so far in the phase (from the barrier)."""
from t22 import *
import sys
from collections import Counter
rng=random.Random(int(sys.argv[1])); n=int(sys.argv[2]); N=int(sys.argv[3]); a=float(sys.argv[4]) if len(sys.argv)>4 else 2
def ext(w,h):
    last=max([i for i,v in enumerate(w) if v==1], default=-1)
    return max(last+1,h+1)
worst=Counter(); ex=[]
for t in range(N):
    L,R=rand_phase(n,rng)
    b=split(L)
    if b is None: continue
    tail=L[b:]
    w,h=absw(L,R,b); E0=ext(w,h); m=None; phis=[]
    c=0
    while c<20000:
        mm=cycle(L,R)
        if mm[0]=='halt': break
        L2,R2=mm[1],mm[2]
        bb=split(L2)
        if bb is None or len(L2)-bb!=len(tail): break
        w2,h2=absw(L2,R2,bb)
        # turn cell: first difference between w and w2
        p=next(i for i in range(max(len(w),len(w2))) if (w[i] if i<len(w) else 0)!=(w2[i] if i<len(w2) else 0))
        assert (w[p] if p<len(w) else 0)==0 and w2[p]==1
        m=p if m is None else min(m,p)
        E=ext(w2,h2)
        phis.append(E+a*m)
        L,R,w,h=L2,R2,w2,h2; c+=1
    if phis:
        # increases of phi over the phase
        inc=max(phis[i]-min(phis[:i]) for i in range(1,len(phis))) if len(phis)>1 else 0
        worst[inc]+=1
        ex.append((max(phis)-phis[0], phis[0], E0, c))
print(sorted(worst.items()))
ex.sort(key=lambda e:-e[0]); print(ex[:5])
