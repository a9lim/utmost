from m2v import *
import itertools, collections, sys
def s(w): return ''.join(map(str,w))
M=int(sys.argv[1]); K=int(sys.argv[2])
best=collections.defaultdict(lambda:(-99,None))
for m in range(1,M+1):
  for t in itertools.product((0,1),repeat=m):
    if t[0]!=1 or t[-1]!=1: continue
    g=-99; arg=None
    for k in range(0,K):
      x=(0,)*k+t
      for q in 'BC':
        r,v=V(q,x)
        if r in 'HE': continue
        gg=len(v)-len(x)
        if gg>g: g=gg; arg=(q,k)
    if g>best[m][0]: best[m]=(g,s(t),arg)
  print(m,best[m])
