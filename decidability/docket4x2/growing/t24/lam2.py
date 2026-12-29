import sys, re
from itertools import product
from collections import Counter
from vmap import *
N=int(sys.argv[1]); B=float(sys.argv[2]) if len(sys.argv)>2 else 3
pat=re.compile(sys.argv[3] if len(sys.argv)>3 else r'^(001)*010')
def lam(R): return len(R)+B*(1 if pat.match(R) else 0)
bad=[];n_=0
for n in range(N+1):
    for ws in product('01',repeat=n):
        R=''.join(ws)
        if R and R[-1]=='0': continue
        if R.startswith(U): continue
        r=nxt(R)
        if not isinstance(r,tuple): continue
        n_+=1
        if lam(r[1])>=lam(R): bad.append((R,r))
print(n_, len(bad)); print(bad[:20])
