# Closed recursion for f(x) = beta(00x) on M2. Words near-first tuples, stripped.
import sys, itertools, functools
sys.setrecursionlimit(1000000)
def strip(w):
    w=list(w)
    while w and w[-1]==0: w.pop()
    return tuple(w)
@functools.lru_cache(maxsize=None)
def F(x):
    x=strip(x)
    if not x: return ('E',None)
    if x[0]==1:
        if len(x)==1: return ('A',(1,0,0,1))
        if x[1]==0: return ('A',strip((1,0,0,1)+x[2:]))
        return ('A',strip((1,0,0,0)+x[2:]))
    # x[0]==0
    k=0
    while 1+k<len(x) and x[1+k]==1: k+=1
    if k>=1:
        if 1+k>=len(x): return ('E',None)
        T,v=F(x[2+k:])
        if T=='E': return ('E',None)
        return ('A',strip((1,0)+(0,)*k+v))
    # x = 0 0 x'
    T,v=F(x[2:])
    if T=='E': return ('E',None)
    if T=='D': return ('A',strip((1,0)+v))
    assert v[:2]==(1,0) or v==(1,), v
    u=v[2:]
    T2,v2=F(u)
    if T2=='E': return ('E',None)
    return ('D',strip((0,0)+v2))
if __name__=='__main__':
    sys.path.insert(0,'.')
    from m2mac import visit
    N=int(sys.argv[1]); bad=0
    for n in range(0,N+1):
        for x in itertools.product((0,1),repeat=n):
            if n and x[-1]==0: continue
            r,t,_=visit('B',(0,0)+x)
            a=(r, strip(t) if r not in 'HE' else None)
            b=F(x)
            if a!=b:
                bad+=1
                if bad<10: print(x,a,b)
    print('bad',bad)
