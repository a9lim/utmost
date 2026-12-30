import os as _os, sys as _sys
_sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', 'gliders3'))
# For each excursion, the position of the 1 just below the excursion's leftmost change point.
# Count, for each such position p, how many excursions in a row (with no change below p in between) bump the gap above p.
import random, sys, collections
from t20cells import step_turn
def stk_to_cells(L,R):
    S=set(); p=0
    for g in L:
        p -= g+1; S.add(p)
    p=0
    for g in R:
        p += g+1; S.add(p)
    return S,0
def excursions(S,x,limit=10**6):
    res=[]; fmin=None; n=0
    while n<limit:
        wall=max(S) if S else x
        isE=(x>wall) or (x==wall-1)
        if isE and n>0:
            res.append((fmin, set(S), x)); fmin=None
        if not any(r>x for r in S) and x-1 not in S and x-2 in S and all(x-3-i not in S for i in range(4)) and x-7 in S:
            return res,'cyc'
        r=step_turn(S,x)
        if r[0]!='T': return res,r[0]
        S2,x2=r[1],r[2]
        d=S.symmetric_difference(S2)
        if d:
            f=min(d); fmin=f if fmin is None else min(fmin,f)
        S,x=S2,x2; n+=1
    return res,'limit'
def below(S,f):
    c=[q for q in S if q<f]
    return max(c) if c else None
rnd=random.Random(int(sys.argv[1]))
hist=collections.Counter(); ex={}
for it in range(int(sys.argv[2])):
    n=rnd.randint(20,200)
    w=[rnd.randint(0,1) for _ in range(n)]
    for i in range(1,n):
        if w[i] and w[i-1]: w[i]=0
    l=list(reversed(w)); L=[]; z=0
    for c in l:
        if c: L.append(z); z=0
        else: z+=1
    if rnd.random()<0.5: L0,R0=L,[0]
    else: L0,R0=[1]+L,[]
    S,x=stk_to_cells(L0,R0)
    res,fate=excursions(S,x)
    # sequence of p values (the 1 below each excursion's change point), using the tape before that excursion
    ps=[]
    prevS=S
    for fmin,S2,x2 in res:
        p=below(prevS,fmin) if fmin is not None else None
        ps.append(p); prevS=S2
    # runs: for each index i, count consecutive j>=i with p_j >= p_i until the next j with p_j == p_i ... simpler: count, for each p, max number of times p occurs with all intermediate p' >= p
    for i,p in enumerate(ps):
        if p is None: continue
        cnt=1
        for j in range(i+1,len(ps)):
            if ps[j] is None or ps[j]<p: break
            if ps[j]==p: cnt+=1
        hist[cnt]+=1
        if cnt>=3 and cnt not in ex: ex[cnt]=(L0,R0,fate)
print(sorted(hist.items()))
for k in ex: print(k, ex[k][2], ex[k][1], ex[k][0][:30])
