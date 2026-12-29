from m2v import *
import itertools, collections, sys
def val(w): return sum(c<<i for i,c in enumerate(w))
def s(w): return ''.join(map(str,w)) if w is not None else '-'
N=int(sys.argv[1])
cnt=collections.Counter(); bad=[]
for n in range(1,N+1):
  for u in itertools.product((0,1),repeat=n):
    if u[-1]==0: continue
    r,v1=V('C',u)
    if r!='D': continue
    a=(0,)+tuple(v1); b=(0,0,0)+tuple(u)
    ok=val(a)<val(b)
    cnt[(len(strip(a))-len(strip(b)),ok)]+=1
    if not ok: bad.append((s(u),s(v1)))
print(sorted(cnt.items()))
for b in bad[:20]: print(b)
