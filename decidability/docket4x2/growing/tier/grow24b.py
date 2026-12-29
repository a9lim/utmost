import sys
from itertools import product
from collections import Counter
sys.argv=['x','0','0']
exec(open('kdep24.py').read().split('N = int')[0])
N=int(__import__('os').environ.get('N','15'))
bad=[]; c=Counter(); memo={}
def nx(R):
    if R not in memo: memo[R]=nxt(u*2+R)
    return memo[R]
for n in range(N+1):
    for ws in product('01',repeat=n):
        R=''.join(ws)
        if R!=R.rstrip('0') or R.startswith(u): continue
        r=nx(R)
        if not isinstance(r,tuple): continue
        R2=r[1]; d=len(R2)-len(R)
        if d>=0:
            r2=nx(R2)
            c[('grow', isinstance(r2,tuple))]+=1
            if isinstance(r2,tuple): bad.append((R,R2,r2))
        else: c['fall']+=1
print(c)
for b in bad[:20]: print(b)
gs=Counter()
for R,r in memo.items():
    if isinstance(r,tuple) and len(r[1])>=len(R): gs[(r[0]-2, r[1][:11])]+=1
print(gs.most_common(12))
