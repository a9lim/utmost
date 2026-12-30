"""Beam search for long streaks (E visits between reads of new input; bumping the unread rest is free).
python3 beam3.py t20|t19 WIDTH MAXGAP ROUNDS SEED"""
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', 'gliders3'))

import sys, random
from t20stk import step as step20
from t19stk import turn as step19
S0=10**7
def mk(machine):
    if machine=='t20':
        return step20, (lambda R: R==[] or R==[0]), 4, [([1,S0],[]),([S0],[0])]
    return step19, (lambda R: R==[]), 3, [([1,1+z,S0],[]) for z in range(14)]
def advance(step,isE,wall,L,R,limit=400000):
    sinceE=0; n=0
    while n<limit:
        if R==[] and L[:2]==[1,wall]: return ('cyc',L,R,sinceE)
        m=0
        while m<len(L) and L[m]==1: m+=1
        if m<len(L) and L[m]>=S0: return ('need',L,R,sinceE)
        r=step(L,R)
        if r[0]!='T': return (r[0],L,R,sinceE)
        L,R=r[1],r[2]; n+=1
        if isE(R): sinceE+=1
    return ('limit',L,R,sinceE)
def main(machine,width,maxgap,rounds,seed):
    step,isE,wall,starts=mk(machine)
    rnd=random.Random(seed)
    beam=[([],L,R,0) for L,R in starts]
    best=(0,None)
    for rd in range(rounds):
        cand=[]
        for word,L,R,bst in beam:
            j=[i for i,v in enumerate(L) if v>=S0][0]
            off=L[j]-S0
            opts=[('.',L[:j])]+[(v,L[:j]+[v+off,S0]) for v in range(maxgap)]
            for v,L2 in opts:
                kind,L3,R3,s3=advance(step,isE,wall,list(L2),list(R))
                w2=word+[v]
                if kind=='need':
                    if s3>best[0]: best=(s3,w2)
                    cand.append((w2,L3,R3,max(bst,s3)))
        if not cand: break
        rnd.shuffle(cand)
        cand.sort(key=lambda c:-c[3])
        beam=cand[:width]
        print(rd,len(cand),'best',best,flush=True)
main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]))
