"""The AT2 frontier map as two mutually recursive word functions (tape order).
F(w): the next frontier word (|w|+2 cells); G(w): Arr(w 0)'s content (|w|+1 cells).
'E' = the head reaches cell -1, 'H' = halts; both absorb.
  F(W 0) = G(W) 00      G(W 0) = G(W) 1
  F(W 11) = G(W) 001    G(W 11) = W 000
  F(Y 001) = F(F(Y)) 1  G(Y 001) = F(Y) 00
  F(Y 101) = G(Y 101) = H
  F, G of '', '1', '01' = E
"""
import sys
sys.setrecursionlimit(1000000)
from functools import lru_cache
def cat(a,*bs):
    if a in ('E','H'): return a
    for b in bs: a=a+b
    return a
@lru_cache(maxsize=None)
def F(w):
    if w==() or w==(1,) or w==(0,1): return 'E'
    if w[-1]==0: return cat(G(w[:-1]),(0,0))
    if w[-2]==1: return cat(G(w[:-2]),(0,0,1))
    if w[-3]==1: return 'H'
    f=F(w[:-3])
    return f if f in ('E','H') else cat(F(f),(1,))
@lru_cache(maxsize=None)
def G(w):
    if w==() or w==(1,) or w==(0,1): return 'E'
    if w[-1]==0: return cat(G(w[:-1]),(1,))
    if w[-2]==1: return w[:-2]+(0,0,0)
    if w[-3]==1: return 'H'
    return cat(F(w[:-3]),(0,0))
if __name__=='__main__':
    from fm import dv
    import itertools, random
    bad=cnt=0
    for L in range(0,15):
        for t in itertools.product((0,1),repeat=L):
            r=dv(list(t),edge=True); s=F(t); cnt+=1
            exp = tuple(r[1]) if r[0]=='V' else ('H' if r[0]=='H' else 'E')
            if s!=exp:
                bad+=1
                if bad<5: print(t,r[:2],s)
    random.seed(9)
    for it in range(5000):
        t=tuple(random.randint(0,1) for _ in range(random.randint(15,80)))
        r=dv(list(t),edge=True); s=F(t); cnt+=1
        exp = tuple(r[1]) if r[0]=='V' else ('H' if r[0]=='H' else 'E')
        bad+= s!=exp
    print('checked',cnt,'bad',bad)
