import sys
from itertools import product
from collections import Counter
from wall import walkall
from vmap import nxt
U='00010'; k=3; s=15
N=int(sys.argv[1])
c=Counter(); ex={}
for n in range(N+1):
    for ws in product('01',repeat=n):
        R=''.join(ws)
        if R and R[-1]=='0': continue
        if R.startswith(U): continue
        r=nxt(R,k)
        if not (isinstance(r,tuple) and r[0]==0): continue
        w=U*k+R
        S={i for i,ch in enumerate(w) if ch=='1'}
        e,out=walkall(S,0)
        seq=[]; passed=False; prevx=None
        for x,S2 in out[1:]:
            if x>=s: passed=True
            if passed and x<s and (prevx is None or prevx>=s):
                seq.append(''.join(('[%d]'%(j in S2)) if j==x else str(int(j in S2)) for j in range(s-5,s+3)))
            prevx=x
        key=' | '.join(seq[:6])
        c[key]+=1; ex.setdefault(key,(R,r[1]))
for kk,v in c.most_common(): print(v,kk,ex[kk])
