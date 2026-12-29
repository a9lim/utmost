import sys, re
from itertools import product
from collections import Counter
from sw import sw
N=int(sys.argv[1])
pat=re.compile(r'^(0+)1((?:0{3,}1)*)(0+)$')
c=Counter(); bad=[]
seen=set()
for n in range(1,N+1):
    for ws in product('01',repeat=n):
        W='0'+''.join(ws)
        if W[-1]=='0': continue
        r=sw(W)
        if r[0] not in 'abc': continue
        Q=(W+'0'*50)[:r[3]+1]
        if Q in seen: continue
        seen.add(Q)
        out=r[2]
        m=pat.match(out)
        if not m: bad.append((r[0],Q,out)); continue
        gaps=[len(g) for g in re.findall('0+',m.group(2))]
        c[(r[0],len(m.group(1)),len(m.group(3)), min(gaps) if gaps else 99)]+=1
print(sorted(c.items())); print(bad[:10])
