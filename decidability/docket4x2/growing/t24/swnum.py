import sys
from itertools import product
from collections import Counter, defaultdict
from sw import sw
N=int(sys.argv[1])
rows=[]
for n in range(1,N+1):
    for ws in product('01',repeat=n):
        W='0'+''.join(ws)
        if W[-1]=='0': continue
        r=sw(W)
        if r[0] in 'abc':
            Q=(W+'0'*50)[:r[3]+1]
            rows.append((r[0],Q,r[2]))
seen=set(); R=[]
for t in rows:
    if t[1] in seen: continue
    seen.add(t[1]); R.append(t)
def val(w,base=2): return sum(base**i for i,c in enumerate(w) if c=='1')
for m in [2,3,4,5,6,7,9]:
    for base in [2,-2,-1]:
        tab=defaultdict(Counter)
        for typ,Q,out in R:
            tab[val(Q,base)%m][typ]+=1
        pure=all(len(v)==1 for v in tab.values())
        if pure: print('pure',m,base,dict(tab))
# check output vs input value relation
for typ,Q,out in R[:40]:
    print(typ,Q,out,val(Q),val(out),val(Q)-val(out), val(Q,-2)-val(out,-2))
