"""Iterate the round map from random clean states to the end of the phase; compare the outcome
(end/halt) with the machine, and count rounds against |x|."""
from roundmodel import *
rng=random.Random(int(sys.argv[1])); n=int(sys.argv[2]); N=int(sys.argv[3])
bad=0; worst=0
for t in range(N):
    x=[rng.randint(0,1) for _ in range(rng.randint(0,n))]
    y=[]
    for v in x:
        if v==1 and y and y[-1]==1: v=0
        y.append(v)
    if y and y[-1]==1: y[-1]=0
    x0=y; x=y; rounds=0
    while True:
        k,ts2,x2=round_map(x)
        if k in ('barrier','halt'): out=('end' if k=='barrier' else 'halt'); break
        x=tokL(ts2)+x2; rounds+=1
    L=x0+[1,1]; R=[0,1]
    r=run_phase(L,R,maxc=10**6)
    if r[0]!=out: bad+=1; print('BAD',x0,out,r)
    worst=max(worst, rounds/max(1,len(x0)))
print('mismatches',bad,'max rounds/|x|',worst)
