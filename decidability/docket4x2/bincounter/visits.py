#!/usr/bin/env python3
"""visits.py: right-frontier D-visits from D:L[0], run-length view.  visits.py L [maxvisits]"""
import sys, re
from fast import T, in_closed

def rle(cells):
    s=''.join(map(str,cells)).lstrip('0')
    return ' '.join(g if g[0]=='1' else str(len(g)) for g in re.findall(r'1+|0+', s))

def visits(L, maxv=40, cap=10**6):
    ones={i for i,c in enumerate(L) if c=='1'}
    head=len(L); q=3
    lo1=min(ones) if ones else None
    out=[]
    for t in range(cap):
        x=1 if head in ones else 0
        hi1=max(ones) if ones else -1
        if q==3 and x==0 and head>hi1:
            lo=min(ones) if ones else head
            out.append((t, rle([1 if i in ones else 0 for i in range(lo, head)])))
            if len(out)>=maxv: return out,'more'
        if ones and head<=min(ones)+2:
            if in_closed(q,{k:1 for k in ones if k<=head+3},head,min(ones)): return out,'closed@%d'%t
        if not ones and in_closed(q,{},head,None): return out,'closed@%d'%t
        tr=T[q][x]
        if tr is None: return out,'halt@%d'%(t+1)
        w,d,q=tr
        if w: ones.add(head)
        else: ones.discard(head)
        head+=d
    return out,'cap'

if __name__=='__main__':
    L=sys.argv[1]; mv=int(sys.argv[2]) if len(sys.argv)>2 else 40
    o,r=visits(L,mv)
    for t,s in o: print(t,s)
    print(r)
