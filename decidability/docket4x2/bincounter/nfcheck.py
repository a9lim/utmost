#!/usr/bin/env python3
"""nfcheck.py N: at every frontier visit after the first excursion, the runs right of the
leftmost cell ever touched (excluding the run containing it) are all 2 or 6, then the accumulator.
Reports violations and the shape of the tail."""
import sys, itertools, collections, re
from fast import T, in_closed

def runs_of(ones, lo, hi):
    s=''.join('1' if i in ones else '0' for i in range(lo, hi))
    out=[]; pos=lo
    for m in re.finditer(r'1+|0+', s):
        g=m.group(); out.append((g[0], len(g), lo+m.start())); 
    return out

def run(L, cap=2*10**6):
    ones={i for i,c in enumerate(L) if c=='1'}
    head=len(L); q=3
    touched=head  # leftmost cell visited so far (excluding start)
    visits=[]
    for t in range(cap):
        x=1 if head in ones else 0
        hi1=max(ones) if ones else -10**9
        if t>0: touched=min(touched, head)
        if q==3 and x==0 and head>hi1:
            visits.append((t, frozenset(ones), head, touched))
        if ones and head<=min(ones)+2 and in_closed(q,{k:1 for k in ones if k<=head+3},head,min(ones)): return visits,'closed'
        if not ones and in_closed(q,{},head,None): return visits,'closed'
        tr=T[q][x]
        if tr is None: return visits,'halt'
        w,d,q=tr
        if w: ones.add(head)
        else: ones.discard(head)
        head+=d
    return visits,'cap'

N=int(sys.argv[1])
stats=collections.Counter(); bad=[]
tails=collections.Counter()
for n in range(N+1):
    for bits in itertools.product('01',repeat=n):
        L=''.join(bits)
        vs,r=run(L)
        for k,(t,ones,head,touched) in enumerate(vs):
            if k<2: continue
            lo=min(ones)
            rs=runs_of(ones, lo, head)
            # tail
            s=''.join('1' if i in ones else '0' for i in range(max(lo,head-6), head))
            tails[s[-5:]]+=1
            # runs of 1s strictly right of the run containing (or first after) 'touched'
            ones_runs=[(ln,st) for (c,ln,st) in rs if c=='1']
            idx=None
            for j,(ln,st) in enumerate(ones_runs):
                if st+ln-1>=touched: idx=j; break
            if idx is None: stats['notop']+=1; continue
            rest=ones_runs[idx+1:]
            # drop the accumulator (last run)
            body=[ln for ln,st in rest][:-1]
            ok=all(x in (2,6) for x in body)
            stats['ok' if ok else 'bad']+=1
            if not ok and len(bad)<15: bad.append((L,k,t,''.join('1' if i in ones else '0' for i in range(lo,head)), touched-lo))
print(stats); print(tails.most_common(10))
for b in bad: print(b)
