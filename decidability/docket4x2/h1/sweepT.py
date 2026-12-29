# Sweep transducer for the H1 C-macro on zipper (L,R): L = cells left of head (nearest first), R = cells from head.
# State: (Ltop, W) where Ltop = top K cells of L (rest of L = finalized output), W = pushed-back/known prefix of R (rest = unread X).
# From LV: L=[] (blank, but blank-left is special: treat L as 'blank' sentinel), R = 0::1::Q.
import sys
from collections import deque
K=int(sys.argv[1]) if len(sys.argv)>1 else 4
BL='b'  # blank-left sentinel (infinite blanks): reading it gives 0 and stays
def step(L, W):
    """one macro step on (L,W) with L a list possibly ending in BL sentinel; W must have >=2 cells.
       returns ('ok',L,W) | ('halt',) | ('needL',) if L access beyond known; or ('needW',) if W too short"""
    if len(W)<2: return ('needW',)
    a,b=W[0],W[1]
    if (a,b)==(0,1): return ('ok',[0,1]+L,W[2:])
    if (a,b)==(1,0): return ('halt',)
    if (a,b)==(1,1):
        if not L: return ('needL',)
        h=L[0]
        if h==BL: return ('ok',L,[0,1,0]+W[2:])
        return ('ok',L[1:],[h,1,0]+W[2:])
    # 00: walk
    j=0
    while True:
        if j>=len(L): return ('needL',)
        if L[j]==BL:
            # blank: x is blank cell; then hd L'' is blank too
            return ('ok',L[j:],[0]+[1]*(j+3)+W[2:])
        if L[j]==0:
            rest=L[j+1:]
            if not rest: return ('needL',)
            h=rest[0]
            if h==BL: return ('ok',rest,[0]+[1]*(j+3)+W[2:])
            return ('ok',rest[1:],[h]+[1]*(j+3)+W[2:])
        j+=1
def explore():
    start=((BL,),(0,1))
    trans={}; seen={start}; q=deque([start])
    while q:
        st=q.popleft(); Lt,W=st
        for x in (0,1):
            L=list(Lt); Wl=list(W)+[x]; out=[]; res=None
            for it in range(1000):
                r=step(L,Wl)
                if r[0]=='needW': break
                if r[0]=='halt': res='halt'; break
                if r[0]=='needL': res='turn'; break
                _,L,Wl=r
                while True:
                    if L and L[-1]==BL:
                        if len(L)>K+1: out.append(L[-2]); L=L[:-2]   # drop sentinel: rest is now output
                        else: break
                    elif len(L)>K: out.append(L[-1]); L=L[:-1]
                    else: break
            if res:
                trans[(st,x)]=(res,None,None); continue
            ns=(tuple(L),tuple(Wl))
            trans[(st,x)]=('go',ns,tuple(out))
            if ns not in seen: seen.add(ns); q.append(ns)
            if len(seen)>20000: print('too many'); return seen,trans
    return seen,trans
seen,trans=explore()
from collections import Counter
print('K',K,'states',len(seen), Counter(v[0] for v in trans.values()))
if len(sys.argv)>2:
    for st in sorted(seen, key=str):
        for x in (0,1):
            v=trans.get((st,x))
            print(st,x,'->',v)
