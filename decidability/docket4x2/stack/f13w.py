import sys
sys.setrecursionlimit(100000)
# words: strings over 'z','p' nearest first. F per Check.lean
from functools import lru_cache
@lru_cache(maxsize=None)
def F(w):
    if w.startswith('zp'): return ('b','z'+w[2:])
    if w.startswith('zzp'):
        r=F(w[3:])
        return None if r is None else (r[0],'pp'+r[1])
    if w.startswith('p'):
        r=F(w[1:])
        if r is None: return None
        if r[0]=='b': return ('d','z'+r[1])
        r2=F('p'+r[1])
        if r2 is None: return None
        return ('d','p'+r2[1]) if r2[0]=='b' else ('b','pp'+r2[1])
    return None
def E(w):
    r=F('pp'+w)
    return r[1] if r and r[0]=='d' else None
def chain(w,cap=10**6):
    n=0
    while n<cap:
        x=E(w)
        if x is None: return n
        w=x; n+=1
    return None
def words(W):
    # all words of weight exactly W
    if W==0: yield ''; return
    if W>=1:
        for x in words(W-1): yield 'z'+x
    if W>=2:
        for x in words(W-2): yield 'p'+x
Wmax=int(sys.argv[1])
best=0
for W in range(int(sys.argv[2]) if len(sys.argv)>2 else 0,Wmax+1):
    bw=None;bn=-1
    for w in words(W):
        n=chain(w)
        if n is None: print('NOFINISH',w); continue
        if n>bn: bn,bw=n,w
    best=max(best,bn)
    print(W,bn,bw,flush=True)
    F.cache_clear()
