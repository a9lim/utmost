"""potodd.py SPEC L CAP [MODE]: f = number of maximal 1-runs of odd length on the tape (head cell included as
written). Over every start of L cells that halts within CAP: the rises of f in one step, its change across
each B-frontier step, and between consecutive B-frontier visits."""
import sys, itertools
from collections import Counter
from sim import parse
spec=sys.argv[1]; L=int(sys.argv[2]); cap=int(sys.argv[3]); tm=parse(spec)
def f(tape):
    ps=sorted(p for p,v in tape.items() if v)
    n=0; run=0; prev=None
    for p in ps:
        if prev is not None and p==prev+1: run+=1
        else:
            if run%2: n+=1
            run=1
        prev=p
    if run%2: n+=1
    return n
rise=Counter(); atv=Counter(); btw=Counter(); runs=0
for bits in itertools.product((0,1),repeat=L):
    for h in range(L):
        for q in range(4):
            tape={i:b for i,b in enumerate(bits)}; pos=h; qq=q; hist=[]; halted=False
            for t in range(cap):
                x=tape.get(pos,0); ones=[p for p,v in tape.items() if v]
                vis = qq==1 and x==0 and (not ones or pos>max(ones) or pos<min(ones))
                fv=f(tape); hist.append((fv,vis))
                tr=tm[qq,x]
                if tr is None: halted=True; break
                w,d,q2=tr; tape[pos]=w; pos+=d; qq=q2
            if not halted: continue
            runs+=1
            last=None
            for i,(fv,vis) in enumerate(hist):
                if i and fv>hist[i-1][0]: rise[fv-hist[i-1][0]]+=1
                if vis:
                    if i+1<len(hist): atv[hist[i+1][0]-fv]+=1
                    if last is not None: btw[fv-last]+=1
                    last=fv
print(runs,'halting runs')
print('rises of f in one step:',sorted(rise.items()))
print('change of f at a B-frontier step:',sorted(atv.items()))
print('change between consecutive B-frontier visits:',sorted(btw.items()))
