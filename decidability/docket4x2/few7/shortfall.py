import random, sys, itertools
from collections import Counter
from hcell import runfull
OFF=200
C=Counter(); ex={}
def handle(w):
    s,r=runfull(w)
    M=-10**9
    for k in range(1,len(s)):
        reach,tape,p=s[k]
        M=max(M,reach)
        if k+1<len(s):
            nr=s[k+1][0]
            d=M-nr
            C[d]+=1
            if d not in ex: ex[d]=(''.join(map(str,w)),k)
mode=sys.argv[1]
if mode=='ex':
    for n in range(int(sys.argv[2])+1):
        for w in itertools.product([0,1],repeat=n): handle(list(w))
else:
    random.seed(1)
    for t in range(int(sys.argv[2])): handle([random.randint(0,1) for _ in range(int(mode))])
for d in sorted(C): print(d, C[d], ex[d])
