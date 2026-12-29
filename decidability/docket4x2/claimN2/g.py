import sys, functools, itertools
sys.setrecursionlimit(1000000)
def norm(w): return w.rstrip('0')
P0={'A':('B','0'),'B':('C','1'),'C':('B','1')}
@functools.lru_cache(maxsize=None)
def G(v):
    """returns ('X',) closed or (s, w) ; v normalized"""
    v=norm(v)
    if v=='' or v=='1101': return ('X',)
    if v[0]=='0':
        r=G(v[1:])
        if r[0]=='X': return r
        s,a=P0[r[0]]; return (s,a+r[1])
    if v=='1' or v[1]=='0': return ('B','1101'+v[2:])
    r=G(v[2:])
    if r[0]=='X': return r
    s,w=r
    if s=='A': return ('B','11'+w)
    if s=='B': return ('A','01'+w)
    assert w[0]=='1'
    return G('0'+w[1:])
def growth(v,r):
    if r[0]=='X': return None
    return len(norm(r[1]))-len(norm('11'+v))
def words(n):
    for k in range(n+1):
        for R in itertools.product('01',repeat=k):
            u=''.join(R)
            if u and u[-1]=='0': continue
            yield u
