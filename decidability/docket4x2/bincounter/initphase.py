#!/usr/bin/env python3
"""initphase.py N: from every frontier configuration Q:L[0] (|L| <= N), count the right-frontier visits
before the first standard deep visit D: X 0 1111 0 [0] (or 1111 0 [0] at the left end), or the outcome."""
import sys, itertools
from collections import Counter
from fast import T, in_closed

def first_standard(q, cells, cap=10**6):
    head=len(cells)
    ones={k for k,c in enumerate(cells) if c}
    visits=0
    for t in range(cap):
        x=1 if head in ones else 0
        hi=max(ones) if ones else -1
        lo=min(ones) if ones else None
        if head>hi and x==0:
            if q==3:
                # standard: cells head-5..head-1 = 0 1 1 1 1 0? i.e. head-1 = 0, head-5..head-2 = 1, head-6 = 0 or beyond lo
                if (head-1 not in ones and all(head-k in ones for k in (2,3,4,5)) and head-6 not in ones):
                    return 'standard', visits
            visits+=1
        if lo is None or head<=lo+2:
            if in_closed(q,{k:1 for k in ones if k<=head+3},head,lo): return 'closed',visits
        tr=T[q][x]
        if tr is None: return 'halt',visits
        w,mv,nq=tr
        if w: ones.add(head)
        else: ones.discard(head)
        head+=mv; q=nq
    return 'cap',visits

N=int(sys.argv[1])
c=Counter()
for n in range(0,N+1):
    for L in itertools.product((0,1),repeat=n):
        for q in range(4):
            o,v=first_standard(q,list(L))
            c[(o,v)]+=1
print(sorted(c.items()))
