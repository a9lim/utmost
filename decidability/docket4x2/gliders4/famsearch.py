import os as _os, sys as _sys
_sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', 'gliders3'))
import random, sys, collections
from streak1 import streak_of
machine=sys.argv[1]; rnd=random.Random(int(sys.argv[2])); N=int(sys.argv[3])
best=collections.defaultdict(lambda:None); c=collections.Counter()
for it in range(N):
    P=[1]
    for t in range(rnd.randint(2,8)):
        if rnd.random()<0.4: P+= [1]*rnd.randint(1,14)
        else: P.append(rnd.choice([2,3,4,5,6,7,8,rnd.randint(2,30)]))
    R0=[] if (machine=='t19' or rnd.random()<0.5) else [0]
    if R0==[0]: P=P[1:]
    r=streak_of(machine,P,R0)
    if r[0] in ('first','notexact'): continue
    c[(r[0],r[1])]+=1
    k=(r[0],r[1])
    if best[k] is None or sum(x+1 for x in P)<sum(x+1 for x in best[k][0]): best[k]=(P,R0)
for k in sorted(c): print(k,c[k],best[k])
