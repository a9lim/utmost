from vmap import *
import sys
from itertools import product
from collections import Counter
N=int(sys.argv[1])
c=Counter(); ex=[]
for n in range(N+1):
    for ws in product('01',repeat=n):
        R=''.join(ws)
        if R and R[-1]=='0': continue
        if R.startswith(U): continue
        r=nxt(R)
        if not isinstance(r,tuple): c['end']+=1; continue
        c['d=%d'%r[0]]+=1
        if r[0]==0:
            r2=nxt(r[1])
            ex.append((R,r[1],r2))
print(c)
cc=Counter((R[:2], r2 if not isinstance(r2,tuple) else 'V') for R,R1,r2 in ex)
print(cc)
for e in ex[:40]: print(e)
