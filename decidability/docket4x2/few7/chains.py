import random, itertools, sys
from fsim import run
N=int(sys.argv[1]); K=int(sys.argv[2])
seen=0
for n in range(0,N+1):
    for w in itertools.product([0,1],repeat=n):
        v,r,t=run(list(w),maxsteps=200000)
        if len(v)-1>=K:
            print(''.join(map(str,w)),r)
            for (t_,f,g,reach) in v: print('   ',f,reach,g)
            seen+=1
            if seen>12: sys.exit()
