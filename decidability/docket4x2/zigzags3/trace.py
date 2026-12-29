"""Trace a phase: cycle, kind, turn cell p, extent E, tape."""
from t22 import *
import sys
def ext(w,h):
    last=max([i for i,v in enumerate(w) if v==1], default=-1)
    return max(last+1,h+1)
def trace(L,R,maxc=400,out=print):
    b=split(L); tail=L[b:]
    w,h=absw(L,R,b); c=0
    out('    0 E=%3d       %s'%(ext(w,h),s(w,h)))
    while c<maxc:
        mm=cycle(L,R)
        if mm[0]=='halt': out('halt'); return
        L2,R2=mm[1],mm[2]
        bb=split(L2)
        if bb is None or len(L2)-bb!=len(tail): out('end'); return
        w2,h2=absw(L2,R2,bb)
        p=next(i for i in range(max(len(w),len(w2))) if (w[i] if i<len(w) else 0)!=(w2[i] if i<len(w2) else 0))
        c+=1
        out('%5d E=%3d p=%3d %s %s'%(c,ext(w2,h2),p,mm[3],s(w2,h2)))
        L,R,w,h=L2,R2,w2,h2
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); n=int(sys.argv[2])
    k=int(sys.argv[3])
    for t in range(k): L,R=rand_phase(n,rng)
    trace(L,R)
