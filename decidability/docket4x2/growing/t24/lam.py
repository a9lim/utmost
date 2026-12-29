import sys
from itertools import product
from collections import Counter
from vmap import *
N=int(sys.argv[1])
pairs=[]
for n in range(N+1):
    for ws in product('01',repeat=n):
        R=''.join(ws)
        if R and R[-1]=='0': continue
        if R.startswith(U): continue
        r=nxt(R)
        if not isinstance(r,tuple): continue
        pairs.append((R,r[0],r[1]))
c=Counter()
for R,d,R2 in pairs:
    c[(d, R[:2]=='01', R2[:2]=='01', len(R2)-len(R))]+=1
for k,v in sorted(c.items()): print(k,v)
