from m2v import *
import itertools, collections, random, sys
def s(w): return ''.join(map(str,w)) if w is not None else '-'
N=int(sys.argv[1])
g=collections.Counter(); ex={}
for n in range(0,N+1):
  for w in itertools.product((0,1),repeat=n):
    if n and w[-1]==0: continue
    for q in 'BC':
      r,v=V(q,w)
      if r in 'HE': continue
      d=len(v)-len(w); g[(q,r,d)]+=1
      if (q,r,d) not in ex: ex[(q,r,d)]=s(w)+' -> '+s(v)
for k in sorted(g): print(k,g[k],ex[k])
