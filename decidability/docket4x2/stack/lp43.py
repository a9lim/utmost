# Can some window-weighted cost rank the recursion of the lazy-S stack machine of #43?
# Measure Phi(l, s) = sum_i w[feature(s, i)] + pi[l]; need Phi(child) <= Phi(parent) - 1 on every observed call edge.
import sys, random, itertools
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
sys.setrecursionlimit(200000)
EDGES=set()
@lru_cache(maxsize=None)
def T(l, s):
    top, tail = s[0], s[1:]
    key=(l,s)
    def call(l2, s2):
        EDGES.add((key,(l2,s2)))
        return T(l2, s2)
    if top=='R':
        return ('F',('S',0))+s if l=='1' else ('A0',)+s
    if top=='A':
        return ('F',('S',0))+tail if l=='1' else ('A0',)+tail
    if top=='A0':
        return ('A',('S',0))+tail if l=='0' else None
    if top=='F':
        if l=='0':
            t=call('0',tail); return None if t is None else ('F',)+t
        t=call('1',tail); return None if t is None else call('0',t)
    if top[0]=='S':
        m=top[1]
        if l=='0': return (('S',m+1),)+tail
        if m%2==0:
            j=m//2; t=call('0',tail)
            return None if t is None else ('F',)+(('S',0),)*(j+1)+t
        j=(m-1)//2; t=tail
        for _ in range(j+2):
            t=call('1',t)
            if t is None: return None
        return call('0',t)
def feed(w):
    s=('R',)
    for l in w:
        s=T(l,s)
        if s is None: return
def main(K, width, nwords, L, seed=1):
    random.seed(seed)
    words=[]
    W2=''.join(map(str,[0,0,1,1,1,0,1,0,1,1,0,1,0,0,0,0,1,0,1,0,1,1,1,0,0,0,1,0,0,1,1,0,0,0,1,1,1,0,1,0,0,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,1,0,1,1,0,0,1,0,0,1,1,1,1,0,0,1,1,0,0,0,1,1,0,0,1,0,0,1,1,1,0,0,0,0,1,1]))
    words.append(W2)
    for n in range(1,13):
        words += [''.join(t) for t in itertools.product('01',repeat=n)]
    for _ in range(nwords):
        words.append(''.join(random.choice('01') for _ in range(L)))
    for w in words: feed(w)
    def ab(c):
        if isinstance(c,tuple): return ('S',min(c[1],K))
        return c
    feats={}
    def fv(s):
        v={}
        for i in range(len(s)):
            f=tuple(ab(c) for c in s[i:i+width])
            j=feats.setdefault(f,len(feats))
            v[j]=v.get(j,0)+1
        return v
    rows=[]
    for (p,c) in EDGES:
        vp=fv(p[1]); vc=fv(c[1])
        rows.append((vp,p[0],vc,c[0]))
    nf=len(feats); nv=nf+2
    A=lil_matrix((len(rows),nv)); b=-np.ones(len(rows))
    for r,(vp,lp,vc,lc) in enumerate(rows):
        for j,x in vc.items(): A[r,j]+=x
        for j,x in vp.items(): A[r,j]-=x
        A[r,nf+int(lc)]+=1; A[r,nf+int(lp)]-=1
    bounds=[(0,None)]*nf+[(None,None)]*2
    res=linprog(np.r_[np.ones(nf),0,0],A_ub=A.tocsr(),b_ub=b,bounds=bounds,method='highs')
    print(f'K={K} width={width} edges={len(rows)} features={nf} status={res.status} {res.message[:60]}')
    return res, feats
if __name__=='__main__':
    K=int(sys.argv[1]); width=int(sys.argv[2])
    main(K,width,int(sys.argv[3]),int(sys.argv[4]))
