import sys, random
from collections import Counter
from vmap import nxt
random.seed(int(sys.argv[1])); T=int(sys.argv[2]); L=int(sys.argv[3])
c=Counter(); ex={}
for _ in range(T):
    n=random.randint(1,L)
    R='01'+''.join(random.choice('01') for _ in range(n))+'1'
    r=nxt(R,3)
    if not (isinstance(r,tuple) and r[0]==0): continue
    R2=r[1]
    key=R2[:12]
    nx=nxt(R2,3)
    c[(key, nx if not isinstance(nx,tuple) else ('V',nx[0]))]+=1
    ex.setdefault(key,(R,R2))
for kk,v in c.most_common(30): print(v,kk,ex[kk[0]])
