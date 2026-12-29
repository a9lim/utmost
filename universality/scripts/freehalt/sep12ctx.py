import sys, random
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ends'))
import sep12 as S
from collections import defaultdict
tab=S.parse(S.ROWS); rng=random.Random(5)
C=defaultdict(lambda: defaultdict(set))
for inst in range(300):
    d=rng.randint(2,5)
    cmds=S.random_cmds(rng,d) if rng.random()<0.5 else [rng.randint(0,1) for _ in range(1<<d)]
    q=[]
    for _ in range(rng.randint(0,7)): q+=[1] if rng.random()<0.5 else [0,1]
    t=dict(enumerate(S.layout(cmds,rng.randint(1,4),q))); pos,st=-2,'M'; prev='start'
    for step in range(200000):
        s=t.get(pos,0); C[st][prev].add(s)
        e=tab[(st,s)]
        if e is None: break
        t[pos]=e[0]; pos+=e[1]; prev=st+str(s); st=e[2]
for st in S.NAMES:
    print(st, ' '.join(f"{p}->{''.join(map(str,sorted(v)))}" for p,v in sorted(C[st].items())))
