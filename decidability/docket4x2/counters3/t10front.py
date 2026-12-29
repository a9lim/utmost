"""Right-frontier visits of T10 outside the closed set, from structured random starts."""
import random, sys
sys.path.insert(0, 'counters3'); import audit
SPEC='0LA1LB_0RC1RB_1LA0RD_0RB---'
T=audit.parse(SPEC); pats=audit.load('triage/sets/%s.evctr2'%SPEC)
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 0)
units=['000','010']*6+['1010','10','110','001','011','1000','11010','100','0110']
from collections import Counter
hist=Counter(); ex={}
for it in range(3000):
    k=rng.randint(2,9)
    w='11'+''.join(rng.choice(units) for _ in range(k))
    cells=[int(c) for c in w]
    tape=bytearray(4096)+bytearray(cells)+bytearray(4096); pos=4096; q=1
    hi=4096+len(cells)-1
    fv=0; t=0; fate='open'
    while t<2000000:
        if t%8==0 and audit.member(pats,q,tape,pos): fate='enter'; break
        a=T[q,tape[pos]]
        if a is None: fate='halt'; break
        w2,d,q2=a
        if pos>hi: hi=pos; fv+=1
        tape[pos]=w2; pos+=d; q=q2; t+=1
    hist[(fate,fv)]+=1
    if (fate,fv) not in ex or len(ex[(fate,fv)])>len(w): ex[(fate,fv)]=w
for k in sorted(hist): print(k, hist[k], ex[k])
