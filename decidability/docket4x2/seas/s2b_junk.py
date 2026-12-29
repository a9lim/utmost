#!/usr/bin/env python3
"""S2 RightHalf probe: the junk J at each A visit at the right end (left word with its maximal
nearest (1 0)* stripped, far blanks trimmed), and the words on which J fails to fall from one
visit to the next, by fate. Usage: s2b_junk.py M (imports s2b_right.py)."""
import sys, itertools
from collections import Counter
from s2b_right import W, Dm, N
def visitsJ(L, cap=100000):
    n=len(L)+3; off=n+5
    tape=bytearray(off+cap//2+20)
    w=[1,0,1]+L
    for i,x in enumerate(w): tape[off-1-i]=x
    pos=off; q=0; hi=off-1; lo=off-n; Js=[]
    def J(p):
        # left word nearest first from p-1 down to lo, strip maximal (1 0)* prefix, trim far zeros
        k=p-1
        while k-1>=lo and tape[k]==1 and tape[k-1]==0: k-=2
        l=lo
        while l<=k and tape[l]==0: l+=1
        return max(0,k-l+1)
    Js.append(J(pos))
    for t in range(cap):
        s=tape[pos]
        if q==0 and s==1: return 'halt',Js
        if q in (1,2) and pos>hi: return 'cyc',Js
        if q==1 and s==0 and pos<lo:
            j=pos+1
            while j<=hi and tape[j]==0: j+=1
            if j<=hi and (j-pos-1)%2==0: return 'left',Js
        if q==0 and pos>hi and t>0: Js.append(J(pos))
        nw=W[q][s]; d=Dm[q][s]; nq=N[q][s]
        tape[pos]=nw
        if nw and pos>hi: hi=pos
        if nw and pos<lo: lo=pos
        pos+=d; q=nq
    return 'long',Js
M=int(sys.argv[1])
for n in range(0,M+1):
    bad=Counter(); ex=[]
    for L in itertools.product([0,1],repeat=n):
        r,Js=visitsJ(list(L))
        for a,b in zip(Js,Js[1:]):
            if b>=a:
                bad[r]+=1
                if len(ex)<3: ex.append((''.join(map(str,L)),Js,r))
                break
    print(n,'J nondecreasing:',dict(bad),ex,flush=True)
