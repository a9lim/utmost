"""At each clean state (R = 0 1) print the tape with the left sweep's read region marked
(| at the turn cell): absolute from the barrier."""
from t22 import *
from m22 import g
import sys
def toks(L):
    t=[]; i=0
    while True:
        if g(L,i)==1: t.append('e'); i+=1
        elif g(L,i+1)==1:
            if g(L,i+2)==1: return t,'halt',i
            t.append('b'); i+=3
        else: return t,'turn',i
def show_clean(L,R,c):
    b=split(L); w,h=absw(L,R,b)
    tk,end,i=toks(L)
    # read region: cells h-1 .. h-i (absolute), turn cells h-i-1 (L[i]... ) L[i] is index i nearest first => absolute h-1-i
    p=h-1-i  # absolute index of L[i] (the farther 0 of the turn pair is L[i+1])
    t=s(w,h)
    # mark: insert '|' before absolute p
    kind=''.join(tk)
    return '%4d %-8s %s'%(c, (kind if len(kind)<9 else kind[:3]+'..'+kind[-3:]), t[:p]+'|'+t[p:])
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); n=int(sys.argv[2]); N=int(sys.argv[3]); which=int(sys.argv[4]) if len(sys.argv)>4 else 0
    best=[]
    for t in range(N):
        L,R=rand_phase(n,rng)
        r=run_phase(L,R)
        best.append((r[1],L,R))
    best.sort(key=lambda z:-z[0])
    c,L,R=best[which]
    def cb(c,L,R):
        if trim(R)==[0,1] or True:
            print(show_clean(L,R,c), trim(R)==[0,1] and 'clean' or '')
    print(run_phase(L,R,cb=cb))
