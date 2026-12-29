import sys, random
from collections import Counter
from wall import walkall
U='00010'; k=3; s=15
random.seed(int(sys.argv[1])); T=int(sys.argv[2])
c=Counter(); ex={}
for _ in range(T):
    P='000001'
    for _ in range(random.randint(0,5)):
        P+='0'*random.randint(3,12)+'1'
    P+='0'*random.randint(1,3)
    X=''.join(random.choice('01') for _ in range(random.randint(0,25)))+'1'
    R=P+X
    w=U*k+R
    S={i for i,ch in enumerate(w) if ch=='1'}
    e,out=walkall(S,0)
    passed=False; mn=None
    for xx,_ in out:
        if xx>=s: passed=True
        if passed: mn=xx if mn is None else min(mn,xx)
    key=(e,mn-s)
    c[key]+=1; ex.setdefault(key,R)
for kk,v in c.most_common(): print(v,kk,ex[kk])
