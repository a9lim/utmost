# GCN run from E(0): tape from 0 is 1 1 R; cells <0 blank. Outcome:
#  ('ret', state at -1, tape from 0, steps, frontier) where blank-left walker at head h>=0 is followed to -1
#  ('closed', pattern-ish, steps, frontier)
from sim import T
from closed import inclosed
def gcn(R, maxs=100000):
    tape={i:v for i,v in enumerate([1,1]+list(R))}
    F=max([i for i,v in tape.items() if v])
    p=0;q='D'
    for t in range(maxs):
        if p==-1:
            return ('ret',q,tuple(tape.get(i,0) for i in range(0,F+3)),t,F)
        # blank-left walker at head >= 0: all cells < p blank, q in B/C (or A on 0)
        if q in 'BC' and tape.get(p,0)==0 and all(tape.get(i,0)==0 for i in range(0,p)):
            # walk left: B0->1LC, C0->1LB ; follow to -1
            while p>=0:
                s=tape.get(p,0); w,d,q2=T[(q,s)]; tape[p]=w; p+=d; q=q2; t+=1
            return ('ret',q,tuple(tape.get(i,0) for i in range(0,F+3)),t,F)
        if inclosed(tape,p,q,0,F): return ('closed',q,t,F)
        s=tape.get(p,0); a=T[(q,s)]
        if a is None: return ('halt',)
        w,d,q2=a; tape[p]=w
        if w and p>F: F=p
        p+=d; q=q2
    return ('fuel',)
