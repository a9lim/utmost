"""Recursive spec of the AT2 frontier map (tape order). Outcomes: ('D',w) ('B',w) 'E' 'H'."""
import sys
sys.setrecursionlimit(100000)
from functools import lru_cache
@lru_cache(maxsize=None)
def Arr(V):
    n=len(V)
    if n==0: return 'E'
    if V[-1]==0:
        r=Arr(V[:-1])
        if r in ('E','H'): return r
        return ('D', r[1]+((1,) if r[0]=='D' else (0,)))
    # ends in 1
    if n>=2 and V[-2]==1: return ('B', V[:-2]+(0,0))
    if n<2: return 'E'           # "1"
    if n==2: return 'E'          # "01"
    if V[-3]==1: return 'H'      # 101
    f=F(V[:-3])                  # Y001
    if f in ('E','H'): return f
    return ('B', f+(0,))
def Chain(X,j):
    while True:
        r=Arr(X)
        if r in ('E','H'): return r
        if r[0]=='D':
            return ('D', r[1]+(0,0)+(1,)*(j-1)) if j>=1 else ('B', r[1]+(0,))
        Xp=r[1]; assert Xp[-1]==0
        X=Xp[:-1]; j+=1
@lru_cache(maxsize=None)
def F(V):
    r=Chain(V,1)
    if r in ('E','H'): return r
    assert r[0]=='D'
    return r[1]
if __name__=='__main__':
    from fm import dv
    import random, itertools
    random.seed(5); bad=0; cnt=0
    for L in range(0,13):
        for t in itertools.product((0,1),repeat=L):
            r=dv(list(t),edge=True); s=F(t)
            if r[0]=='V': ok = (s==tuple(r[1]))
            elif r[0]=='H': ok = (s=='H')
            else: ok = (s=='E')
            cnt+=1
            if not ok:
                bad+=1
                if bad<5: print(t,r[:2],s)
    for it in range(3000):
        t=tuple(random.randint(0,1) for _ in range(random.randint(13,60)))
        r=dv(list(t),edge=True); s=F(t)
        if r[0]=='V': ok = (s==tuple(r[1]))
        elif r[0]=='H': ok = (s=='H')
        else: ok = (s=='E')
        cnt+=1; bad+= (not ok)
    print('checked',cnt,'bad',bad)
