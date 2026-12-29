import itertools, sys, re
from epoch import epoch, rl
best={}
n=int(sys.argv[1]); K=int(sys.argv[2])
for nn in range(1,n+1):
  for ks in itertools.product(range(2,K+1),repeat=nn):
    D='0'.join('1'*k for k in ks)
    chain=[ks]; cur=D
    while True:
        r=epoch(cur)
        if r[0]!='ext': break
        cur=r[2]; chain.append(rl(cur))
        if len(chain)>50: break
    L=len(D)
    if len(chain)>best.get(L,(0,))[0]: best[L]=(len(chain),chain,r[0])
for L in sorted(best): print(L,best[L][0],best[L][2],best[L][1][:8])
