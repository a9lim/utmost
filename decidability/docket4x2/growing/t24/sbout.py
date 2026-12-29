import sys
from itertools import product
from collections import Counter
from wall import walkall
U='00010'; k=3; s=15
N=int(sys.argv[1]); pre=sys.argv[2] if len(sys.argv)>2 else '00000100001'
c=Counter(); ex={}
for n in range(N+1):
    for ws in product('01',repeat=n):
        Y=''.join(ws)
        R=pre+Y
        if R[-1]=='0': continue
        w=U*k+R
        S={i for i,ch in enumerate(w) if ch=='1'}
        e,out=walkall(S,0)
        x,S2=out[-1]
        mn=min(xx for xx,_ in out[1:] if True)
        # min position after first arrival at s
        passed=False; mn2=None
        for xx,_ in out:
            if xx>=s: passed=True
            if passed: mn2=xx if mn2 is None else min(mn2,xx)
        key=(e, x-s if e!='Crun' else 'end', mn2-s)
        c[key]+=1; ex.setdefault(key,Y)
for kk,v in sorted(c.items(),key=lambda t:-t[1]): print(v,kk,ex[kk])
