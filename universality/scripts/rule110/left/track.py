"""Track defects behind the front: list defects at T and at T-dt and match
by width and proximity, printing velocity estimates.
Usage: python track.py T right prefix [dt] [ncells]"""
import sys
from front import setup, evolve
from r110 import defects
T=int(sys.argv[1]); right=sys.argv[2]; pre=sys.argv[3] if len(sys.argv)>3 else ''
dt=int(sys.argv[4]) if len(sys.argv)>4 else 84
nc=int(sys.argv[5]) if len(sys.argv)>5 else 2500
s,off,trust=setup(T,right,pre)
rows,W=evolve(s,T,[T-dt,T])
r1=rows[T]; r0=rows[T-dt]
f1=r1.index('1'); f0=r0.index('1')
d1=defects(r1,f1,min(f1+nc,trust)); d0=defects(r0,f0,min(f0+nc,trust))
print('front',f1-off)
for a,b,pl,pr,w in d1:
    # candidates at T-dt with same width
    best=None
    for a0,b0,_,_,w0 in d0:
        if w0==w:
            v=(a-a0)/dt
            if -0.6<=v<=0.7 and (best is None or abs(v-0.667)<abs(best-0.667)):
                best=v
    print('pos %6d depth %5d cells %3d width %2d  v~%s'%(a-off,a-f1,b-a,w,None if best is None else round(best,3)))
