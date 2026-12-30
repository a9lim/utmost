import os as _os, sys as _sys
_sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', 'gliders3'))
import sys, random
from t20stk import step
S='S'
def needs(L):
    m=0
    while m<len(L) and L[m]==1: m+=1
    if m<len(L) and L[m]==S: return True
    return m+1<len(L) and L[m+1]==S and L[m]!=0
def advance(L,R,nE,steps,limit=200000):
    # run until needs input or terminal
    while steps<limit:
        if R==[] and L[:2]==[1,4]: return ('cyc',L,R,nE,steps)
        if needs(L): return ('need',L,R,nE,steps)
        r=step(L,R)
        if r[0]!='T': return (r[0],L,R,nE,steps)
        L,R=r[1],r[2]; steps+=1
        if R==[] or R==[0]: nE+=1
    return ('limit',L,R,nE,steps)
def main(width, maxgap, rounds, seed):
    rnd=random.Random(seed)
    beam=[(['E1'], [1,S], [], 0, 0), (['E0'],[S],[0],0,0)]
    best=(0,None)
    for rd in range(rounds):
        cand=[]
        for word,L,R,nE,steps in beam:
            j=L.index(S)
            opts=[('.',L[:j])]+[(v,L[:j]+[v,S]) for v in range(maxgap)]
            for v,L2 in opts:
                res=advance(list(L2),list(R),nE,steps)
                kind,L3,R3,nE3,st3=res
                w2=word+[v]
                if nE3>best[0] or (nE3==best[0] and best[1] is None):
                    best=(nE3,w2,kind,st3)
                if kind=='need':
                    cand.append((w2,L3,R3,nE3,st3))
        if not cand: break
        # score: events, then fewer input cells used
        rnd.shuffle(cand)
        cand.sort(key=lambda c:-c[3])
        beam=cand[:width]
        print(rd, len(cand), 'best', best[0], best[2], 'cells', sum(x+1 for x in best[1][1:] if x!='.'), best[1], flush=True)
main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), 1)
