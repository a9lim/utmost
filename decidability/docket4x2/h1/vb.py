# Phases by hysteresis: sweep turns when the head is >3 behind its running max; march turns right
# when the head is >2 ahead of its running min. Check the march turn-right minima strictly decrease.
import sys, random, collections
from h1lib import mstep
from macro import tm_steps_to_C
def phases(T,p,maxn=10**5):
    mode='S'; mx=p; mn=p; rts=[]; sweeps=0; n=0
    while n<maxn:
        ks=[i for i,v in T.items() if v]
        if T.get(p,0)==0 and T.get(p+1,0)==1 and min(ks)==p+1: return rts,'LV',sweeps
        p2=mstep(T,p); n+=1
        if p2 is None: return rts,'H',sweeps
        p=p2
        if mode=='S':
            mx=max(mx,p)
            if p<mx-3: mode='M'; mn=p
        else:
            mn=min(mn,p)
            if p>mn+2: mode='S'; mx=p; rts.append(mn); sweeps+=1
    return rts,'F',sweeps
random.seed(int(sys.argv[1])); st=collections.Counter(); shown=0; jr=collections.Counter()
for t in range(int(sys.argv[2])):
    L=int(sys.argv[3]); bits=[random.randint(0,1) for _ in range(L)]
    T={i:bits[i] for i in range(L)}; q=random.randint(0,3); h=random.randint(0,L-1)
    r=tm_steps_to_C(T,h,q,1000)
    if r is None: continue
    T,p,_=r
    lo=min([i for i,v in T.items() if v] or [p])
    rts,res,sw=phases(T,p)
    ok=all(b<a for a,b in zip(rts,rts[1:]))
    st[(res,ok)]+=1
    if rts: jr['sweeps-vs-junk '+('ok' if len(rts)<=max(0,rts[0]-lo)+2 else 'over')]+=1
    if not ok and shown<3: shown+=1; print(res,rts)
print(st, jr)
