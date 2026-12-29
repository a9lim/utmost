import sys, random
from t13 import *
# At left-sweep steps (B on 0 or C on 1, moving left: no riding wall), record the walls
# strictly inside the hull. Check: is the rightmost one's position non-increasing? leftmost?
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); span=int(sys.argv[3])
up_R=0; up_L=0; tot=0; ex=None; runs=0; gaps=[]
for _ in range(n):
    m=rand_cfg(random.randint(4,span),random.choice([.3,.5,.7]))
    prevR=prevL=None; prevhull=None
    while m.steps<300000:
        if inN(m): break
        q=m.q; h=m.t.get(m.p,0)
        if T[(q,h)] is None: break
        if (q,h) in ((1,0),(2,1)):
            ks=[k for k,v in m.t.items() if v]
            if ks:
                lo,hi=min(ks),max(ks)
                ws=[i for i in range(lo,hi) if m.t.get(i,0)==m.t.get(i+1,0)]
                if ws:
                    R=max(ws); L=min(ws); tot+=1
                    if prevR is not None and R>prevR:
                        up_R+=1
                        if ex is None: ex=(m.steps,prevR,R)
                    if prevL is not None and L>prevL: up_L+=1
                    prevR,prevL=R,L
                    gaps.append(hi-R)
                else: prevR=prevL=None
        m.step()
    runs+=1
print('samples',tot,'rightmost wall moved right',up_R,'leftmost moved right',up_L,'first',ex)
