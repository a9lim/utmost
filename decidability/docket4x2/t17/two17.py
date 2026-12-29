import itertools, sys
from rules17 import mstep, closed
def closed2(c,mode,p):
    if closed(c,mode,p): return True
    o=[i for i in c if c[i]]
    if mode=='D' and p==max(o) and c.get(p,0)==1 and c.get(p-2,0)==0 and c.get(p-3,0)==1: return True
    return False
found=0
for L in range(1,int(sys.argv[1])+1):
  for bits in itertools.product([0,1],repeat=L):
    if bits[0]==0 or bits[-1]==0: continue
    for mode in 'AD':
      for p in range(-1,L+2):
        if mode=='D' and (p<1 or p-1>=L or bits[p-1]==0): continue
        c={i:b for i,b in enumerate(bits)}; m,q=mode,p; g=0
        for n in range(10000):
            if closed2(c,m,q): break
            o=[i for i in c if c[i]]; mx=max(o)
            if m=='D' and q==mx and c.get(q,0)==1: g+=1
            r,m,q=mstep(c,m,q)
            if r=='A2': break
        if g>=2:
            print(''.join(map(str,bits)),mode,p); found+=1
print(found)
