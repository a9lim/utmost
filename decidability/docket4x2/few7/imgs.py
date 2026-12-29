import random, sys, itertools
from collections import Counter
from hcell import runfull
from nonmax import gl
OFF=200
C=Counter(); EX={}
def handle(w):
    s,r=runfull(w)
    n=len(s)
    reach=[s[k+1][0]+OFF for k in range(n-1)]
    M=-1
    for k in range(n-1):
        t=reach[k]
        if t>M:
            tape=s[k+1][1]; p=s[k+1][2]
            img=gl(tape,p+5,t)
            # outcome of next pass relative to t
            if k+1>=n-1: nxt='end'
            else: nxt='NEW' if reach[k+1]>t else 'stay'
            key=(k==0,img,nxt)
            C[key]+=1
            if key not in EX: EX[key]=''.join(map(str,w))
            M=t
mode=sys.argv[1]
if mode=='ex':
    for n in range(int(sys.argv[2])+1):
        for b in itertools.product([0,1],repeat=n): handle(list(b))
else:
    random.seed(int(sys.argv[3]) if len(sys.argv)>3 else 1)
    for t in range(int(sys.argv[2])): handle([random.randint(0,1) for _ in range(int(mode))])
tot=Counter()
for (first,img,nxt),c in C.items(): tot[(first,img)]+=c
for (first,img),c in sorted(tot.items(), key=lambda x:-x[1])[:70]:
    outs={nx:C[(first,img,nx)] for nx in ('end','NEW','stay') if C[(first,img,nx)]}
    print(c,'first' if first else 'later',img,outs)
print(len(tot))
