# wall states: C-walk configurations with C at x < s (strictly left of the wall start), after the first pass
import sys
from itertools import product
from collections import Counter, defaultdict
from wall import walkall
U='00010'; k=3; s=15
N=int(sys.argv[1]); WL=int(sys.argv[2]) if len(sys.argv)>2 else 8
c=Counter(); ends=defaultdict(Counter)
for n in range(N+1):
    for ws in product('01',repeat=n):
        R=''.join(ws)
        if R and R[-1]=='0': continue
        if R.startswith(U): continue
        w=U*k+R
        S={i for i,ch in enumerate(w) if ch=='1'}
        e,out=walkall(S,0)
        passed=False
        for i,(x,S2) in enumerate(out[1:]):
            if x>=s: passed=True
            if passed and x<s:
                win=''.join(('[%d]'%(j in S2)) if j==x else str(int(j in S2)) for j in range(s-10,s+WL))
                c[win]+=1
print(len(c))
for kk,v in sorted(c.items(), key=lambda t:-t[1])[:80]: print(v,kk)
