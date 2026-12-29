import itertools, sys
from collections import Counter, defaultdict
from f12 import run
N=int(sys.argv[1])
T=defaultdict(Counter)
for n in range(N+1):
    for b in itertools.product([0,1],repeat=n):
        w=[1,0,1]+list(b)
        v,r,t=run(w,maxsteps=400000)
        g0=v[0][2]
        key=tuple(g0[:2]) if len(g0)>=2 else tuple(g0)
        if g0[:2]==[1,2]: continue
        if len(v)>=2:
            g1=v[1][2]
            T[key][('ret',)+tuple(g1[:3])]+=1
        else: T[key][r]+=1
for k in sorted(T):
    print(k, dict(T[k].most_common(8)))
