import sys, itertools, functools
from m2F import F, strip
sys.setrecursionlimit(100000)
@functools.lru_cache(maxsize=None)
def depth(x):
    x=strip(x)
    if not x or x[0]==1: return 0
    k=0
    while 1+k<len(x) and x[1+k]==1: k+=1
    if k>=1:
        return 1+depth(x[2+k:]) if 1+k<len(x) else 0
    z=strip(x[2:]); d=depth(z)
    T,v=F(z)
    if T=='A': d=max(d,depth(strip(v[2:])))
    return 1+d
if __name__=='__main__':
  N=int(sys.argv[1])
  for n in range(1,N+1):
    m=0
    for x in itertools.product((0,1),repeat=n):
        if x[-1]: m=max(m,depth(x))
    print(n,m,(n+1)//2)
