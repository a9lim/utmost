import sys, itertools, collections; sys.path.insert(0,'.')
from pred import *
def c00(w): return sum(1 for i in range(len(w)-1) if w[i:i+2]=='00')
N=int(sys.argv[1]); st=collections.Counter(); ex=collections.defaultdict(list)
for n in range(N+1):
    for bits in itertools.product('01',repeat=n):
        w='110'+''.join(bits)
        if n>0 and w.endswith('0'): continue
        rs=runs(w)
        p=next((i for i,r in enumerate(rs) if r%2),None)
        if p is None: continue
        zone00 = 0 in rs[1:p]
        a=actual(w)
        if a[0]!='B': st[(zone00,a[0])]+=1; continue
        d=c00(a[1])-c00(w)
        k=(zone00, 'down' if d<0 else ('same' if d==0 else 'UP'))
        st[k]+=1
        if k[1]=='UP' or (zone00 and d==0): ex[k].append((rs,runs(a[1])))
print(st)
for k in ex: print(k, ex[k][:6])
