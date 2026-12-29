import sys, random
from collections import Counter
from wall import walkall
U='00010'; k=3; s=15
random.seed(int(sys.argv[1])); T=int(sys.argv[2]); L=int(sys.argv[3])
c=Counter(); ex={}; allc=Counter()
for _ in range(T):
    R=''.join(random.choice('01') for _ in range(random.randint(1,L)))+'1'
    if R.startswith(U): continue
    w=U*k+R
    S={i for i,ch in enumerate(w) if ch=='1'}
    e,out=walkall(S,0)
    seq=[]; passed=False; prevx=None
    for x,S2 in out[1:]:
        if x>=s: passed=True
        if passed and x<s and (prevx is None or prevx>=s):
            seq.append(''.join(('[%d]'%(j in S2)) if j==x else str(int(j in S2)) for j in range(s-5,s+4)))
        prevx=x
    d=None
    if e=='V':
        x,S2=out[-1]
        word=''.join('1' if i in S2 else '0' for i in range(x,max(S2)+1))
        kk=0
        while word.startswith(U,5*kk): kk+=1
        d=kk-k
    allc[(e,d)]+=1
    if d==0:
        key=' | '.join(seq[:3]); c[key]+=1; ex.setdefault(key,R)
print(allc)
for kk,v in c.most_common(): print(v,kk,ex[kk])
