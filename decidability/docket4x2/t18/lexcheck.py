# check: at canonical points (after A4), S = cells < u increases lexicographically; also count extensions
import random
from mtrace import mstep
def run(c,mode,p,maxn=10**6):
    c=dict(c)
    ones=[i for i in c if c[i]]
    L0=min(ones+[p])-1; R0=max(ones+[p])+1
    lo=L0; hi=R0
    prevS=None; ok=True; nround=0; maxext=(0,0)
    for n in range(maxn):
        o=[i for i in c if c[i]]
        if mode=='C' and all(c.get(i,0)==0 for i in range(p,max(o+[p])+1)): return 'escR',ok,nround,(L0-min(o+[L0]),max(o+[R0])-R0)
        if mode=='A' and all(c.get(i,0)==0 for i in range(min(o+[p]),p+1)): return 'escL',ok,nround,(L0-min(o+[L0]),max(o+[R0])-R0)
        r,mode,p=mstep(c,mode,p)
        if r=='A2': return 'halt',ok,nround,(L0-min(o+[L0]),max(o+[R0])-R0)
        if r=='A4':
            nround+=1
            S=tuple(c.get(i,0) for i in range(L0-50,p))
            if prevS is not None and not (S>prevS): ok=False
            prevS=S
    return 'run',ok,nround,None
random.seed(11)
bad=0; worst={'halt':(0,0),'escL':(0,0),'escR':(0,0)}; mr=0
for t in range(20000):
    L=random.randint(1,40); c={i:random.randint(0,1) for i in range(L)}
    mode=random.choice('AC'); p=random.randint(-1,L)
    res,ok,nr,ext=run(c,mode,p)
    if not ok: bad+=1
    mr=max(mr,nr)
    if ext: worst[res]=tuple(max(a,b) for a,b in zip(worst[res],ext))
print('lex violations',bad,'max rounds',mr,'max ext (left,right) beyond [min-1,max+1]',worst)
