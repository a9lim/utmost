import sys, random
from collections import Counter
from vmap import nxt
from wall import walkall
U='00010'; k=3; s=15
random.seed(int(sys.argv[1])); T=int(sys.argv[2]); L=int(sys.argv[3])
c=Counter(); ex={}
for _ in range(T):
    R='01'+''.join(random.choice('01') for _ in range(random.randint(1,L)))+'1'
    r=nxt(R,3)
    if not (isinstance(r,tuple) and r[0]==0): continue
    R2=r[1]; w=U*k+R2
    S={i for i,ch in enumerate(w) if ch=='1'}
    e,out=walkall(S,0)
    passed=False; mn=None
    for xx,_ in out:
        if xx>=s: passed=True
        if passed: mn=xx if mn is None else min(mn,xx)
    c[(e,mn-s)]+=1; ex.setdefault((e,mn-s),R)
for kk,v in c.most_common(): print(v,kk,ex[kk])
