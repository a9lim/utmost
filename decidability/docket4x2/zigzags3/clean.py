"""print clean states (R = 0 1 then blanks) of a phase, absolute from the barrier"""
from t22 import *
import sys
rng=random.Random(int(sys.argv[1])); n=int(sys.argv[2])
best=None
for t in range(int(sys.argv[3])):
    L,R=rand_phase(n,rng)
    r=run_phase(L,R)
    if best is None or r[1]>best[0]: best=(r[1],L,R)
c,L,R=best
print('cycles',c)
def cb(c,L,R):
    if trim(R)==[0,1]:
        b=split(L); w,h=absw(L,R,b)
        print('%4d %s'%(c,s(w,h)))
run_phase(L,R,cb=cb)
