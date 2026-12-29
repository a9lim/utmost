"""tchain.py N: returns to the outer frontier of #3 over every word up to N cells (c1 = 1), with the commonest second-visit prefixes and the first multi-return chains."""
from tseg import seg
from itertools import product
import collections, sys
N=int(sys.argv[1])
mx=collections.Counter(); two=[]; p2=collections.Counter()
for n in range(1,N+1):
    for bits in product([0,1],repeat=n-1):
        w=[1]+list(bits)
        if n>1 and w[-1]==0: continue
        k=0; ws=[w]
        while True:
            o,nw,s=seg(ws[-1])
            if o!='V': break
            k+=1; ws.append(nw)
        mx[k]+=1
        if k>=1: p2[''.join(map(str,ws[1][:8]))]+=1
        if k>=2: two.append(ws)
print(dict(mx)); print(p2.most_common(10))
for ws in two[:12]: print(' -> '.join(''.join(map(str,x)) for x in ws))
