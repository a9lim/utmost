import sys, itertools
from functools import lru_cache
sys.setrecursionlimit(1000000)
# digit words over '0','1'; functions return output string or None
@lru_cache(maxsize=None)
def F(x):
    if x[:1]=='1': return '10'+x[1:]
    if x[:1]=='0':
        r=F(x[1:]); return None if r is None else '0'+r
    return None
@lru_cache(maxsize=None)
def Dp(x):
    if x[:1]=='1': return '0'+x[1:]
    if x[:2]=='00':
        r=Dp(x[2:]); return None if r is None else '1'+r
    return None
def lead0(x):
    k=0
    while k<len(x) and x[k]=='0': k+=1
    return k
@lru_cache(maxsize=None)
def S(x):
    if lead0(x)%2==0:
        r=A(x); return None if r is None else '0'+r
    else:
        r=Dp(x[1:]); return None if r is None else '11'+r
@lru_cache(maxsize=None)
def A(x):
    if x[:1]=='1':
        r=F(x[1:]); return None if r is None else S(r)
    if x[:2]=='00':
        r=A(x[2:]); return None if r is None else S(r)
    return None
def chain(x,cap=10**5):
    c=[x]
    while len(c)<cap:
        y=A(x)
        if y is None: return c
        x=y; c.append(x)
    return c
if __name__=='__main__':
    for s in sys.argv[1:]:
        for t in chain(s): print(t)
