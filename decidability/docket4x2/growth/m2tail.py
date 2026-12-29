# tau(t) = max over a <= A of X(0^a t), for tails t starting with 1; compare with R(t)
import sys
from collections import Counter
from m2tab import G, R, s
import itertools
N=int(sys.argv[1]); A=int(sys.argv[2])
c=Counter(); ex={}
for n in range(1,N+1):
    for t in itertools.product((0,1),repeat=n):
        if t[0]!=1 or t[-1]!=1: continue
        xs=[G((0,)*a+t)[4] for a in range(A+1)]
        tau=max(xs); r=R(t)
        # saturation point
        sat=min(a for a in range(A+1) if xs[a]==tau)
        c[(r,tau)]+=1
        ex.setdefault((r,tau),[]).append((s(t),sat))
    G.cache_clear()
for k in sorted(c): print(k,c[k],ex[k][:8])
