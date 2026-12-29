# T26 right-frontier bounce on gap lists. g = [a0,...,ak]: 0^a0 1 0^a1 1 ... 0^ak 1 then blank (nearest first, from x-3)
import sys, random, itertools
from t26g import bnc as simbnc, gaps
HALT='halt'
def F(p,g):
    if not g: return [p+1]
    a=g[0]
    if a==0: return F(p+1,g[1:])
    if a>=2: return [p+1,a-2]+g[1:]
    # a==1
    if len(g)==1: return [p+3,1]
    b=g[1]
    if b==0: return HALT
    if b==1: return [p+3]+g[2:]
    r=F(0,[b-2]+g[2:])
    return HALT if r==HALT else [p+3]+r
def bnc(g):
    r=F(0,g)
    return HALT if r==HALT else [1]+r
def cells(g): return sum(a+1 for a in g)
def tol(g):
    l=[]
    for a in g: l+= [0]*a+[1]
    return l
if __name__=='__main__':
    random.seed(1); bad=0; n=0
    for L in range(0,15):
        for bits in itertools.product((0,1),repeat=L):
            l=list(bits)
            while l and l[-1]==0: l.pop()
            if len(l)<L: continue  # trimmed duplicates
            g=gaps(l)
            r=simbnc(l)
            m=bnc(g)
            if r is None: ok = m==HALT
            elif isinstance(r,tuple): ok = m!=HALT and gaps(r[0])==m and tol(m)==[x for x in r[0]] + [] or (m!=HALT and gaps(r[0])==m)
            else: ok=False
            n+=1
            if not ok:
                bad+=1
                if bad<10: print('MISMATCH', l, g, r if not isinstance(r,tuple) else gaps(r[0]), m)
    print('checked',n,'bad',bad)
