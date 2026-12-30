import sys
from sim import *
from collections import Counter, defaultdict
runs=[int(x) for x in sys.argv[2:]]
c=defaultdict(Counter)
for line in open(sys.argv[1]):
    _,g,S=line.split()
    S=[int(ch) for ch in S]
    w=S[::-1]+[0,0]; q=len(w)
    for i,a in enumerate(runs):
        w+=[1]*a
        if i<len(runs)-1: w+=[0]
    R0=len(w)-1
    t={i:v for i,v in enumerate(w)}
    r=run(t,q,2,fuel=400000)
    assert r[0]=='halt'
    # growth events: find canonical points after first visit right of R0. Re-run step by step is costly; use cans with hi
    for (step,p,tt,hi) in r[2]:
        if hi>R0:
            last=max(i for i in tt if tt[i]==1)
            ng=(hi-R0+1)//2
            tail=''.join('1' if tt.get(i,0) else '.' for i in range(R0-3,last+1))
            c[ng][tail]+=1
for ng in sorted(c):
    print('== growths so far',ng, 'distinct',len(c[ng]))
    for k,v in c[ng].most_common(40): print('  ',v,k)
