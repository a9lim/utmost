import random, sys, itertools
from collections import Counter
from f12 import run
# words starting (1, ...): nearest first 1 0 1 ...
C=Counter(); C3=Counter()
for n in range(int(sys.argv[1])+1):
    for b in itertools.product([0,1],repeat=n):
        w=[1,0,1]+list(b)
        v,r,t=run(w,maxsteps=2*10**6)
        if len(v)>=2: C[tuple(v[1][2][:4])]+=1
        else: C[r]+=1
        if len(v)>=3:
            C3[(tuple(v[1][2][:4]),tuple(v[2][2][:4]))]+=1
for k,c in C.most_common(40): print(c,k)
print('--- second returns from (1,...) words')
for k,c in C3.most_common(20): print(c,k)
