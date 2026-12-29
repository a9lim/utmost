from m2v import *
import itertools, collections, sys
def mu(w): w=strip(w); return sum(1 for c in w if c==0)
def s(w): return ''.join(map(str,w)) if w is not None else '-'
N=int(sys.argv[1])
cnt=collections.Counter(); ex={}
for n in range(1,N+1):
  for u in itertools.product((0,1),repeat=n):
    if u[-1]==0: continue
    for q in 'BC':
      r,v=V(q,u)
      if r in 'HE': continue
      k=(q,r,mu(v)-mu(u),len(strip(v))-len(u))
      cnt[k]+=1
      if k not in ex: ex[k]=(s(u),s(v))
for k in sorted(cnt): print(k,cnt[k],ex[k])
