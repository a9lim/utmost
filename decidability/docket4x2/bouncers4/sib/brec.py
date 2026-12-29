# gap-level recursion for the sibling's bounce: B(g) = ('i', g') [tow g'] | ('ii', g') [0 :: tow g'] | None (halt)
import sys
sys.setrecursionlimit(100000)
def inc(g): return [g[0]+1]+g[1:] if g else []
def flip(o):
    if o is None: return None
    k,g=o
    return ('ii',g) if k=='i' else ('i',[1]+g)
def one(o):
    if o is None: return None
    return (o[0],[1]+o[1])
def B(g):
    if not g: return ('i',[2])
    a=g[0]
    if a==0: return None
    if a>=3: return ('i',[2,a-2]+g[1:])
    if a==2:
        o=B(g[1:])
        if o is None: return None
        if o[0]=='i': return ('i',[2]+o[1])
        return one(B(inc(o[1])))
    return flip(B(inc(g[1:])))
def tow(g):
    w=[1]
    for a in g: w+=[0]*a+[1]
    return w
def strip(w):
    w=list(w)
    while w and w[-1]==0: w.pop()
    return w
if __name__=='__main__':
    import itertools
    import vbrec
    bad=0;n=0
    for L in range(0,9):
        for g in itertools.product(range(0,6),repeat=L):
            g=list(g)
            o=B(g)
            if o is None: w=None
            elif o[0]=='i': w=strip(tow(o[1]))
            else: w=strip([0]+tow(o[1]))
            v=vbrec.VB(tow(g))
            v=None if v[0]=='halt' else strip(([1] if v[0]=='i' else [0])+v[1])
            n+=1
            if w!=v:
                bad+=1
                if bad<5: print(g,o,w,v)
    print(n,'bad',bad)
