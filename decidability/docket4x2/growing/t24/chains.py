from vmap import *
import sys
from itertools import product
from collections import Counter
N=int(sys.argv[1])
memo={}
def nx(R):
    if R not in memo: memo[R]=nxt(R)
    return memo[R]
c=Counter(); late=[]
for n in range(N+1):
    for ws in product('01',repeat=n):
        R=''.join(ws)
        if R and R[-1]=='0': continue
        if R.startswith(U): continue
        cur=R; i=0
        while True:
            r=nx(cur)
            if not isinstance(r,tuple): break
            if r[0]==0:
                c['d0 at step %d'%i]+=1
                if i>0: late.append((R,cur,r))
            cur=r[1]; i+=1
        c['len %d'%i]+=1
print(sorted(c.items()))
for l in late[:20]: print(l)
print([l for l in late if l[1]!='001'][:20])
