# March over token images, right to left. L (nearest first) = Ltop ++ rev(img(t_k)) ++ ... ++ rev(img(t_2)) ++ rev('1011') ++ [BL]
import sys
from collections import deque
from marchT import mstep, is_lv, BL
IMG={'a':'01','b':'011','c':'1011'}
K2=int(sys.argv[1]) if len(sys.argv)>1 else 6
def run_until_needL(L,R,out,Fe):
    for it in range(5000):
        if L and L[-1]==BL and is_lv(L,R): return 'LV',L,R
        r=mstep(L,R)
        if r[0]=='halt': return 'halt',L,R
        if r[0]=='needL': return ('need',L,R) if not (L and L[-1]==BL) else ('?bl',L,R)
        if r[0]=='needR': return ('needR' if not Fe[0] else 'readX'),L,R
        _,L,R=r
        while len(R)>K2: out.append(R[-1]); R=R[:-1]; Fe[0]=False
    return 'fuel',L,R
def explore(starts):
    seen={}; q=deque(); trans={}
    for s in starts:
        seen[s]=len(seen); q.append(s)
    while q:
        st=q.popleft(); Lt,Rt,fe=st
        for tok in ('a','b','c','S'):   # S = startup '1011' then blank
            cells=[int(ch) for ch in reversed(IMG[tok] if tok!='S' else '1011')]
            L=list(Lt)+cells+([BL] if tok=='S' else []); R=list(Rt); out=[]; Fe=[fe]
            # feed: the march consumes L; we stop when it needs beyond the fed cells
            res,L,R=run_until_needL(L,R,out,Fe)
            if res=='need':
                ns=(tuple(L),tuple(R),Fe[0])
                trans[(st,tok)]=('go',ns,tuple(out))
                if ns not in seen: seen[ns]=len(seen); q.append(ns)
            else:
                trans[(st,tok)]=(res,tuple(L),tuple(R),tuple(out))
            if len(seen)>3000: print('too many'); return seen,trans
    return seen,trans
# turn states: after T110 or T0010, the configuration: Ltop=(0,1,1) R=(0,0)+X  (X unread)
starts=[((0,1,1),(0,0),True)]
seen,trans=explore(starts)
from collections import Counter
print('K2',K2,'states',len(seen),Counter(v[0] for v in trans.values()))
if len(sys.argv)>2:
    for st in seen:
        for tok in 'abcS':
            print(seen[st],st,tok,'->',trans[(st,tok)][0], (seen.get(trans[(st,tok)][1]) if trans[(st,tok)][0]=='go' else trans[(st,tok)][1:]), 'out',trans[(st,tok)][-1])
