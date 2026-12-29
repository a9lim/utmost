import itertools, sys
from eiter import run, show
best=[]
R=range(1,9); S=range(1,4)
N=int(sys.argv[1])
for n in range(1,N+1):
    for rs in itertools.product(R,repeat=n):
        for ss in itertools.product(S,repeat=n):
            st=list(zip(rs,ss))
            o,k,ext=run(st,cap=10**5,verbose=False)
            best.append((k,o,ext,show(st)))
best.sort(reverse=True)
for b in best[:25]: print(b)
from collections import Counter
print(Counter(b[1] for b in best))
print('max ext',max(b[2] for b in best))
