from m2v import *
import itertools, collections, sys
def s(w): return ''.join(map(str,w)) if w is not None else '-'
def val(w): return sum(c<<i for i,c in enumerate(w))
N=int(sys.argv[1])
cnt=collections.Counter(); ex={}
for n in range(1,N+1):
  for x in itertools.product((0,1),repeat=n):
    if x[-1]==0: continue
    r,v=V('B',x)
    if r!='D': continue
    z=strip(v[2:])
    ones=sum(z)-sum(x); ln=len(z)-len(x); vv=val(z)<val(x)
    k=(ones,ln,vv)
    cnt[k]+=1
    if k not in ex: ex[k]=(s(x),s(z))
for k in sorted(cnt): print(k,cnt[k],ex[k])
