import sys, random
from t13 import *
# Rightmost interior wall R, sampled at left-sweep steps; report every rise with its step and
# whether a full right sweep (an R1 turn) had happened before it.
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); span=int(sys.argv[3])
rises=[]; late=0; samples=0; strict=0; bounces_noR=[]
for run in range(n):
    m=rand_cfg(random.randint(4,span),random.choice([.3,.5,.7]))
    prevR=None; r1=0; prev=None; lastdrop=0; sinceR=0
    while m.steps<300000:
        if inN(m): break
        q=m.q; h=m.t.get(m.p,0)
        if T[(q,h)] is None: break
        if (q,h)==(1,0) and prev==(3,0): r1+=1; sinceR+=1
        if (q,h) in ((1,0),(2,1)):
            ks=[k for k,v in m.t.items() if v]
            lo,hi=min(ks),max(ks)
            ws=[i for i in range(lo,hi) if m.t.get(i,0)==m.t.get(i+1,0)]
            if ws:
                R=max(ws); samples+=1
                if prevR is not None and R>prevR:
                    rises.append((run,m.steps,r1,prevR,R))
                    if r1>=2: late+=1
                if prevR is not None and R<prevR:
                    strict+=1; bounces_noR.append(sinceR); sinceR=0
                prevR=R
            else: prevR=None
        prev=(q,h); m.step()
print('samples',samples,'rises',len(rises),'late rises (after 2 R1 turns)',late,'drops',strict)
print('rises',rises[:10])
import collections
print('R1 turns between drops of R', sorted(collections.Counter(bounces_noR).items())[:20], 'max', max(bounces_noR) if bounces_noR else None)
