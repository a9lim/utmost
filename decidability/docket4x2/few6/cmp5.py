import random
from ts5 import run
from sim5 import run_visit
def tmchain(r):
    tape={i+1:int(c) for i,c in enumerate(r)}; pos=0; vs=[r.rstrip('0')]
    while True:
        o,tape,pos2,t=run_visit(tape,pos,200000)
        if o!='visit': return o,vs
        hi=max([k for k,v in tape.items() if v]+[pos2])
        vs.append(''.join(str(tape.get(k,0)) for k in range(pos2+1,hi+1)).rstrip('0'))
        pos=pos2
random.seed(5); bad=0
from collections import Counter; C=Counter()
for it in range(3000):
    L=random.randint(1,40); p=random.random()
    r=''.join('1' if random.random()<p else '0' for _ in range(L))
    o1,v1=tmchain(r); o2,v2,n=run(r)
    v2=[x.rstrip('0') for x in v2]
    C[(o1,o2)]+=1
    if v1!=v2: bad+=1; print(r,o1,v1,o2,v2) if bad<5 else None
print(bad,C)
