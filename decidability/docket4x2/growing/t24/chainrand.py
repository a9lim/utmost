import sys, random
from collections import Counter
from vmap import nxt
random.seed(int(sys.argv[1])); T=int(sys.argv[2]); L=int(sys.argv[3]); dens=float(sys.argv[4]) if len(sys.argv)>4 else 0.5
c=Counter(); ex=[]
for _ in range(T):
    n=random.randint(1,L)
    R=''.join('1' if random.random()<dens else '0' for _ in range(n))+'1'
    seq=[]; cur=R
    while True:
        r=nxt(cur,3)
        if not isinstance(r,tuple): seq.append(r); break
        seq.append(r[0]); cur=r[1]
        if len(seq)>500: seq.append('LONG'); break
    nd0=sum(1 for x in seq if x==0)
    after=any(seq[i]==0 and isinstance(seq[i+1],int) for i in range(len(seq)-1))
    c[(nd0,after)]+=1
    if after and len(ex)<5: ex.append((R,seq))
print(c); print(ex)
