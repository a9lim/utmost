# replay: SW on its own output (+ unread rest), at various offsets
import sys, random
from collections import Counter
from sw import sw
random.seed(int(sys.argv[1])); T=int(sys.argv[2]); L=int(sys.argv[3])
c=Counter()
for _ in range(T):
    W='0'+''.join(random.choice('01') for _ in range(random.randint(1,L)))+'1'
    r=sw(W)
    if r[0] not in 'abc': continue
    hi=r[3]; out=r[2]; rest=W[hi+1:]
    full=out+rest
    for off in [0,1,2,3,4]:
        V=full[off:]
        if not V or V[0]!='0': c[(r[0],off,'start1')]+=1; continue
        if off>0 and full[off-1]=='1': c[(r[0],off,'left1')]+=1; continue
        V=V.rstrip('0')
        if not V: c[(r[0],off,'empty')]+=1; continue
        r2=sw(V)
        c[(r[0],off,r2[0])]+=1
for k,v in sorted(c.items()): print(k,v)
