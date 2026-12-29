from m2v import *
import itertools, collections, sys
def s(w): return ''.join(map(str,w))
N=int(sys.argv[1])
mx=0; cnt=collections.Counter(); worst=None; incr=collections.Counter()
for n in range(1,N+1):
  for x in itertools.product((0,1),repeat=n):
    if x[-1]==0: continue
    orb=[x]; cur=x
    while True:
      r,v=V('B',cur)
      if r!='D': break
      z=strip(v[2:])
      orb.append(z); cur=z
      if len(orb)>200: print('long',s(x)); break
    L=[len(o) for o in orb]
    cnt[len(orb)]+=1
    for a,b in zip(L,L[1:]): incr[b-a]+=1
    if len(orb)>mx: mx=len(orb); worst=[s(o) for o in orb]
print(sorted(cnt.items())); print(sorted(incr.items())); print(worst)
