import sys
# chain22.py N: longest run of #22 visits C:.*01[0] from every word of 2..N cells (exhaustive).
from itertools import product
from vmap import parse
tm=parse('1LA0LB_0LC---_1LA0RD_0RD1RC')
def run(word, steps=10**6):
    tape={-(i+1):int(c) for i,c in enumerate(word)}
    q,pos=2,0; visits=0
    lo=-len(word); hi=0
    for t in range(steps):
        x=tape.get(pos,0)
        if q==2 and x==0 and pos>=hi and tape.get(pos-1,0)==1 and tape.get(pos-2,0)==0:
            visits+=1
        if q==0 and x==0 and pos<=lo: return 'A-left',visits,t
        if q==3 and x==0 and pos>=hi: return 'D-right',visits,t
        tr=tm[q,x]
        if tr is None: return 'HALT',visits,t
        w,d,q=tr; tape[pos]=w; pos+=d
        if w: lo=min(lo,pos-d); hi=max(hi,pos-d)
        lo=min(lo,pos); hi=max(hi,pos)
    return 'OUT',visits,steps
import collections
for L in range(2,int(sys.argv[1])+1):
    best=0; arg=None; c=collections.Counter()
    for u in product('01',repeat=L-2):
        w='10'+''.join(u)
        f,v,t=run(w)
        c[f]+=1
        if v>best: best=v; arg=w
    print(L,best,arg,dict(c),flush=True)
