"""Along visit chains of #34: per visit, (d00, dk, d|Y|); longest stretch of dk=0 with d00=0."""
import sys, itertools, collections, random
from vis import *
from pairs import c00
def prefix(rs):
    k=0
    while 1+k<len(rs) and rs[1+k]==6: k+=1
    return k
def ylen(w):
    rs=runs(w); k=prefix(rs); return len(w)-3-7*k
def stats(w):
    seq=[]
    while True:
        r=nextvisit(w)
        if r[0]!='V': seq.append(r[0]); return seq
        w2=r[1]
        seq.append((c00(w2)-c00(w), prefix(runs(w2))-prefix(runs(w)), ylen(w2)-ylen(w), runs(w)))
        w=w2
if __name__=='__main__':
  mx=0; worst=None; tally=collections.Counter()
  random.seed(int(sys.argv[2]))
  for t in range(int(sys.argv[3])):
      n=random.randint(4,int(sys.argv[1]))
      w='110'+''.join(random.choice('01') for _ in range(n)); w=w.rstrip('0')
      if random.random()<0.5:  # bias: fewer 00
          w='110'+''.join(random.choice(['1','1','10','110']) for _ in range(n//2)); w=w.rstrip('0')
      s=stats(w); cur=0
      for e in s:
          if e in ('H','C','F'): break
          d00,dk,dy,_=e
          if d00==0: tally[(dk,dy)]+=1
          if d00==0 and dk==0: cur+=1
          else: cur=0
          if cur>mx: mx=cur; worst=s
  print('max consecutive dk=0 (00 kept):',mx)
  print(sorted(tally.items()))
  if worst:
      for e in worst: print(e)
