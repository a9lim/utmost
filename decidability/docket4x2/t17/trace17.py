import sys
from rules17 import mstep, closed
w=sys.argv[1]; mode=sys.argv[2]; p=int(sys.argv[3]); n=int(sys.argv[4])
c={i:int(ch) for i,ch in enumerate(w)}
for k in range(n):
    lo,hi=-3,max([i for i in c if c[i]]+[p])+3
    s=''.join(('#' if c.get(i,0) else '_') if i==p and mode=='A' else (('I' if c.get(i,0) else 'o') if i==p else ('1' if c.get(i,0) else '.')) for i in range(lo,hi))
    if closed(c,mode,p): print(k,s,'CLOSED'); break
    r,mode,p=mstep(c,mode,p)
    print('%3d %-4s %s'%(k,r,s))
    if mode is None: print('halt'); break
