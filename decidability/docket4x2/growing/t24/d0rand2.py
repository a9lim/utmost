import sys, random, re
from collections import Counter
from wall import walkall
U='00010'; k=3; s=15
random.seed(int(sys.argv[1])); T=int(sys.argv[2]); L=int(sys.argv[3])
c=Counter(); ex={}
pat=re.compile(r'^000001((?:0{3,}1)*)(0*)$')
for _ in range(T):
    n=random.randint(1,L)
    R='01'+''.join(random.choice('01') for _ in range(n))+'1'
    w=U*k+R
    S={i for i,ch in enumerate(w) if ch=='1'}
    e,out=walkall(S,0)
    if e!='V': continue
    x,S2=out[-1]
    hi=max(xx for xx,_ in out)
    word=''.join('1' if i in S2 else '0' for i in range(x,max(S2)+1))
    kk=0
    while word.startswith(U,5*kk): kk+=1
    if kk!=k: continue
    sp=x+5*kk  # s'
    P=''.join('1' if i in S2 else '0' for i in range(sp,hi+1))
    m=pat.match(P)
    c[('ok' if m else 'BAD', P[:8], len(m.group(2)) if m else None)]+=1
    ex.setdefault(('ok' if m else 'BAD', P[:8], len(m.group(2)) if m else None),(R,P))
for kk,v in c.most_common(40): print(v,kk,ex[kk])
