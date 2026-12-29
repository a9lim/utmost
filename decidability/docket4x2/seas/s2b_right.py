#!/usr/bin/env python3
"""S2 RightHalf probe: from A at the right end with left word 1 0 1 L (all L up to length M), the
fate (halt; cyc = B/C past the last 1, the right cycler; left = B at the left end with 0^(2k) 1 to
its right, the proved left half), the number of later A visits at the right end, and whether the
trimmed span falls from visit to visit. Usage: s2b_right.py M."""
import sys, itertools
from collections import Counter
# S2 = 1LB---_0RC0LD_1RB1RA_0LB0LC ; states A0 B1 C2 D3
W=[[1,None],[0,0],[1,1],[0,0]]; Dm=[[-1,None],[1,-1],[1,1],[-1,-1]]; N=[[1,None],[2,3],[1,0],[1,2]]
def fate(L, cap=100000):
    n=len(L)+3; off=n+5; size=n+5+cap//2+10
    tape=bytearray(size+off)
    w=[1,0,1]+L
    for i,x in enumerate(w): tape[off-1-i]=x
    pos=off; q=0; hi=off-1  # hi: rightmost possibly-nonzero
    lo=off-n
    visits=[]
    for t in range(cap):
        s=tape[pos]
        if q==0 and s==1: return 'halt',t,visits
        if q in (1,2) and pos>hi: return 'cyc',t,visits
        if q==1 and s==0 and pos<lo:
            # B at left end on 0: check right word 0^(2k) 1
            j=pos+1
            while j<=hi and tape[j]==0: j+=1
            if j<=hi and (j-pos-1)%2==0: return 'left',t,visits
        if q==0 and pos>hi and t>0:
            # trimmed left span
            l=lo
            while l<pos and tape[l]==0: l+=1
            visits.append((t,pos-l, tuple(tape[l:pos][-3:])))
        nw=W[q][s]; d=Dm[q][s]; nq=N[q][s]
        tape[pos]=nw
        if nw and pos>hi: hi=pos
        if nw and pos<lo: lo=pos
        pos+=d; q=nq
        if pos<0 or pos>=len(tape): return 'oob',t,visits
    return 'long',cap,visits
if __name__=='__main__':
    M=int(sys.argv[1])
    for n in range(0,M+1):
        c=Counter(); worst=(0,None); nv=Counter(); bad=0
        for L in itertools.product([0,1],repeat=n):
            r,t,v=fate(list(L))
            c[r]+=1; nv[len(v)]+=1
            if t>worst[0]: worst=(t,''.join(map(str,L)))
            spans=[n+3]+[x[1] for x in v]
            if any(b>=a for a,b in zip(spans,spans[1:])): bad+=1
        print(n,dict(c),'visits',dict(sorted(nv.items())),'worst',worst,'span-nondecr',bad,flush=True)
