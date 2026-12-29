import random, sys
from collections import Counter
from hcell import runfull
OFF=200
C=Counter(); ex={}
random.seed(int(sys.argv[3]))
for trial in range(int(sys.argv[2])):
    w=[random.randint(0,1) for _ in range(int(sys.argv[1]))]
    s,r=runfull(w)
    R=[s[k+1][0] for k in range(len(s)-1)]
    M=-10**9; run=0; best=0
    for t in R:
        if t<=M: run+=1; best=max(best,run)
        else: run=0
        M=max(M,t)
    C[best]+=1
    if best not in ex: ex[best]=(''.join(map(str,w)),R)
print(sorted(C.items()))
for b in sorted(ex):
    if b>=2: print(b,ex[b])
