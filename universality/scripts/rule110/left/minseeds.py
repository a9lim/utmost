"""Shortest seeds (on zeros) reaching each of the six front states.
python minseeds.py LMAX T"""
import sys
from which import which
LMAX=int(sys.argv[1]); T=int(sys.argv[2]) if len(sys.argv)>2 else 2500
best={}
count={}
for L in range(1,LMAX+1):
    for v in range(1<<(L-1)):
        p='1'+(format(v,'0%db'%(L-1)) if L>1 else '')
        if p[-1]!='1': continue      # trailing zeros are not part of a seed
        w=which(p,T,160)
        k=None if w is None else w[0]
        count[(L,k)]=count.get((L,k),0)+1
        if k not in best: best[k]=p; print('state',k,'first seed',p,flush=True)
for L in range(1,LMAX+1):
    print(L,{k:c for (l,k),c in sorted(count.items(),key=str) if l==L})
