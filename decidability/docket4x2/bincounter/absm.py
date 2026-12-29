#!/usr/bin/env python3
"""absm.py: the abstract state machine behind E, its realization as a run list, and the measure.

State S = (P, T, L, R, a), read left to right:
  P  list of (r, s): untouched runs, s the gap after (the last s is the gap before T)
  T  the top run
  L  a lone 2 one cell after T
  R  region tokens (g, k), g the gap before the token: k in 'Z' (11011), 'O' (111111), 'W' (11, g >= 2), 'B' (1111)
  a  the gap before the accumulator 1111 0 [0]
Checks E(real(S)) == real(step(S)) and that the measure (len, kappa, complement) falls lexicographically.
"""
import random, sys
from emap import E

def real(S):
    P,T,L,R,a=S
    st=[list(x) for x in P]
    gaps=[g for g,k in R]+[a]   # gap before each token, then before the accumulator
    st.append([T, None])
    if L: st[-1][1]=1; st.append([2,None])
    st[-1][1]=gaps[0]
    for idx,(g,k) in enumerate(R):
        nxt=gaps[idx+1]
        if k=='Z': st.append([2,1]); st.append([2,nxt])
        elif k=='O': st.append([6,nxt])
        elif k=='W': st.append([2,nxt])
        elif k=='B': st.append([4,nxt])
    return [tuple(x) for x in st]

def block(g,m):
    """tokens for m 2s with gap-before g (g >= 2 if m odd), inner gaps 1"""
    out=[]
    if m%2==1: out.append((g,'W')); g=1
    for _ in range(m//2): out.append((g,'Z')); g=1
    return out

def jblock(j):
    """the j 2s right after a new top: (L, tokens)"""
    if j%2==1: return True, [(1,'Z')]*((j-1)//2)
    return False, [(1,'Z')]*(j//2)

def step(S):
    P,T,L,R,a=S
    # 1. region
    k=None
    for i in range(len(R)-1,-1,-1):
        if R[i][1]!='O': k=i; break
    if k is not None:
        g,kind=R[k]
        if kind=='B': return ('halt',)
        newk=(g,'O') if kind=='Z' else (g-1,'B')
        R2=R[:k]+[newk]+[(g2+1,'Z') for g2,_ in R[k+1:]]
        return ('next',(P,T,L,R2,a+1))
    Rz=[(g2+1,'Z') for g2,_ in R]
    # 2. L
    if L: return ('next',(P,T+4,False,Rz,a+1))
    # 3. the carry reaches T and P
    runs=list(P)+[(T,None)]
    # gap before run idx: runs[idx-1][1]; gap after T is R[0].g or a (only used for blocks)
    after=[g for g,_ in R][:1] or [a]
    gapafter=[s for _,s in P]+[after[0]]
    i=None
    for idx in range(len(runs)-1,-1,-1):
        if runs[idx][0]%3!=0: i=idx; break
    if i is None: return ('closed',)
    r=runs[i][0]
    if r%3==1: return ('halt',)
    j=(r-2)//3
    Lnew,toks=jblock(j)
    # blocks of the passed runs right of i (runs i+1..), each with gap-before = gapafter[idx-1]+1
    for idx in range(i+1,len(runs)):
        toks+=block(gapafter[idx-1]+1, runs[idx][0]//3)
    # the j-block's last gap / the new top's gap: if no tokens yet and no L, the first passed block's gap-before carries it
    # the gap right after run i (gapafter[i]) +1 is the gap-before of the first token after the j-block
    # fix: the first token after the j-block gets gap-before gapafter[i]+1
    jl=len(jblock(j)[1])
    # rebuild properly
    toks=[]
    Lnew,jt=jblock(j)
    toks+=jt
    first_after_j=True
    for idx in range(i+1,len(runs)):
        g=gapafter[idx-1]+1
        toks+=block(g, runs[idx][0]//3)
    toks+=Rz
    # note: Rz's first token had gap-before = gap after T = gapafter[-1]; +1 applied already
    if i>0 and P[i-1][1]==1:
        P2=P[:i-1]; T2=P[i-1][0]+4
    elif i>0:
        P2=P[:i-1]+[(P[i-1][0],P[i-1][1]-1)]; T2=4
    else:
        P2=[]; T2=4
    return ('next',(P2,T2,Lnew,toks,a+1))

def phi(T,L):
    c=T%3
    if c==2 and not L: return 1+2*(((T-2)//3)%2)
    if c==1 and L: return 2+2*(((T+2)//3)%2)
    if L: return 1
    return 0

def measure(S):
    P,T,L,R,a=S
    ln=len(P)+1
    kap= phi(T,L) if not P else 2*P[-1][1]+(1 if L else 0)
    n=len(R); val=0
    for g,k in R: val=2*val+(1 if k in 'OB' else 0)
    return (ln,kap,(1<<n)-1-val)

def check(st, cap=100000):
    if not st: return 'empty',0
    S=(st[:-1], st[-1][0], False, [], st[-1][1])
    assert real(S)==st, (real(S),st)
    n=0
    while n<cap:
        a=E(real(S)); b=step(S)
        if a[0]!=b[0]: return ('MISMATCH-kind',S,a,b)
        if a[0]!='next': return a[0],n
        if real(b[1])!=a[1]: return ('MISMATCH',S,real(b[1]),a[1])
        if not measure(b[1])<measure(S): return ('NOFALL',S,b[1],measure(S),measure(b[1]))
        S=b[1]; n+=1
    return 'cap',n

if __name__=='__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
    from collections import Counter
    c=Counter(); bad=0
    for t in range(int(sys.argv[2]) if len(sys.argv)>2 else 20000):
        n=random.randint(1,6)
        st=[(random.randint(1,14),random.randint(1,4)) for _ in range(n)]
        res=check(st)
        c[res[0]]+=1
        if res[0] not in ('halt','closed'):
            bad+=1
            if bad<5: print(st,res)
    print(c)
