# March transducer: from the sweep's turn. Zipper (L,R), C reads R[0],R[1].
# State: (Ltop, Rtop, xflag) ; L = Ltop ++ OUT (sweep output, read on demand) ; R = Rtop ++ (X if F empty else F ++ X)
# We read OUT cells (branch) when needed; we finalize R cells deeper than K2 into F (emitted).
import sys
from collections import deque
K2=int(sys.argv[1]) if len(sys.argv)>1 else 3
BL='b'
def mstep(L,R):
    if len(R)<2: return ('needR',)
    a,b=R[0],R[1]
    if (a,b)==(0,1): return ('ok',[0,1]+L,R[2:])
    if (a,b)==(1,0): return ('halt',)
    if (a,b)==(1,1):
        if not L: return ('needL',)
        h=L[0]
        if h==BL: return ('ok',L,[0,1,0]+R[2:])
        return ('ok',L[1:],[h,1,0]+R[2:])
    j=0
    while True:
        if j>=len(L): return ('needL',)
        if L[j]==BL: return ('ok',L[j:],[0]+[1]*(j+3)+R[2:])
        if L[j]==0:
            rest=L[j+1:]
            if not rest: return ('needL',)
            h=rest[0]
            if h==BL: return ('ok',rest,[0]+[1]*(j+3)+R[2:])
            return ('ok',rest[1:],[h]+[1]*(j+3)+R[2:])
        j+=1
def is_lv(L,R):
    # LV first-of-pair: L all blank, R = 0 1 0 0 ...
    return L==[BL] and R[:4]==[0,1,0,0]
def run_state(Lt,Rt,emitted, Fempty, xs):
    """run macro steps; return outcome. xs: list of OUT cells available to read (for exploration we read one at a time)"""
    pass
def explore(start):
    seen={start:0}; q=deque([start]); trans={}
    while q:
        st=q.popleft(); Lt,Rt,Fe=st
        for x in (0,1,BL):
            L=list(Lt)+[x]; R=list(Rt); out=[]; res=None; Fempty=Fe
            for it in range(2000):
                if L and L[-1]==BL and is_lv(L,R): res='LV'; break
                r=mstep(L,R)
                if r[0]=='halt': res='halt'; break
                if r[0]=='needL':
                    if L and L[-1]==BL: res='?bl'; break
                    break   # need next OUT cell -> new state
                if r[0]=='needR':
                    res='needR' if not Fempty else 'readX'; break
                _,L,R=r
                while len(R)>K2: out.append(R[-1]); R=R[:-1]; Fempty=False
            if res=='LV':
                trans[(st,x)]=('LV',tuple(L),tuple(R),tuple(out)); continue
            if res:
                trans[(st,x)]=(res,tuple(L),tuple(R),tuple(out)); continue
            ns=(tuple(L),tuple(R),Fempty)
            trans[(st,x)]=('go',ns,tuple(out))
            if ns not in seen:
                seen[ns]=len(seen); q.append(ns)
                if len(seen)>5000: print('too many'); return seen,trans
    return seen,trans
start=((0,1,1),(0,0),True)
seen,trans=explore(start)
from collections import Counter
print('K2',K2,'states',len(seen),Counter(v[0] for v in trans.values()))
if len(sys.argv)>2:
    for st in seen:
        for x in (0,1,BL):
            if (st,x) in trans: print(st,x,'->',trans[(st,x)])
