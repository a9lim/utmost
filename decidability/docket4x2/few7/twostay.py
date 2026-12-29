import random, sys, itertools
from collections import Counter
from hcell import runfull
OFF=200
C=Counter(); ex=[]
def handle(w):
    s,r=runfull(w)
    reaches=[s[k][0] for k in range(1,len(s))]  # reach of pass ending at visit k (pass k-1)
    # pass j (from visit j) reach = s[j+1][0], j=0..len(s)-2 ; returning passes only
    R=[s[j+1][0] for j in range(len(s)-1)]
    M=-10**9
    stays=[]
    for j,t in enumerate(R):
        st = t<=M
        stays.append(st)
        M=max(M,t)
    for j in range(len(stays)-1):
        if stays[j] and stays[j+1]:
            C['two']+=1
            if len(ex)<5: ex.append((''.join(map(str,w)),R))
    C['passes']+=len(R)
mode=sys.argv[1]
if mode=='ex':
    for n in range(int(sys.argv[2])+1):
        for w in itertools.product([0,1],repeat=n): handle(list(w))
else:
    random.seed(1)
    for t in range(int(sys.argv[2])): handle([random.randint(0,1) for _ in range(int(mode))])
print(C); 
for e in ex: print(e)
