"""Survey the left front for many prefixes.  For each prefix (random, or
given) on zeros, or followed by ether, run T steps and report the
front-frame period at depths < DEPTH and the sequence of defect widths in
the 1500 cells behind the front, plus emission gaps.  Usage:
python survey.py T DEPTH right NSEEDS LEN [rngseed]"""
import sys, random
from front import setup, evolve, front_period
from r110 import defects
T=int(sys.argv[1]); depth=int(sys.argv[2]); right=sys.argv[3]
N=int(sys.argv[4]); L=int(sys.argv[5]); rs=int(sys.argv[6]) if len(sys.argv)>6 else 1
rng=random.Random(rs)
classes={}
for k in range(N):
    pre='1'+''.join(rng.choice('01') for _ in range(L-1))
    s,off,trust=setup(T,right,pre)
    rows,W=evolve(s,T,range(T-260,T+1))
    p=front_period(rows,T,depth,pmax=256)
    r=rows[T]; f=r.index('1')
    d=defects(r,f,min(f+1500,trust))
    ws=tuple(w for a,b,pl,pr,w in d)
    em=[T-3*(a-f)/5 for a,b,pl,pr,w in d]
    gaps=tuple(round(em[i]-em[i+1]) for i in range(len(em)-1))
    key=(p,ws[:12],gaps[:12])
    classes.setdefault(key,[]).append(pre)
for key,v in sorted(classes.items(),key=lambda kv:-len(kv[1])):
    print(len(v),'period',key[0],'widths',key[1],'gaps',key[2],'e.g.',v[0])
