"""Test: absolute distance from the first odd run's right end to the word's right end, across visits."""
import sys, itertools, collections, random
from vis import *
def fo_end(w):
    # index (in w) of the last cell of the first odd run of 1s, or None
    i=0; n=len(w)
    while i<n:
        if w[i]=='1':
            j=i
            while j<n and w[j]=='1': j+=1
            if (j-i)%2: return j-1
            i=j
        else: i+=1
    return None
def mu(w):
    p=fo_end(w)
    if p is None: return None
    return len(w)-1-p
if __name__=='__main__':
  st=collections.Counter(); ex=collections.defaultdict(list)
  N=int(sys.argv[1])
  for n in range(N+1):
    for bits in itertools.product('01',repeat=n):
      w='110'+''.join(bits)
      if n and w.endswith('0'): continue
      r=nextvisit(w)
      if r[0]!='V': continue
      w2=r[1]
      a=mu(w); b=mu(w2)
      # absolute: w2's index j  <-> w index j-2; right end may grow
      qa=len(w)-1; qb=len(w2)-1-2
      if a is None or b is None: st['none',a is None,b is None]+=1; continue
      pa=qa-a; pb=qb-b
      k=('p+' if pb>pa else ('p0' if pb==pa else 'p-'), 'q+' if qb>qa else ('q0' if qb==qa else 'q-'), 'mu-' if b<a else ('mu0' if b==a else 'mu+'))
      st[k]+=1
      if len(ex[k])<5: ex[k].append((runs(w),runs(w2)))
  for k,v in sorted(st.items(),key=str): print(k,v)
  for k in ex:
      if 'mu-' not in k: print(k,ex[k])
