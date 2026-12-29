import random, sys
from collections import Counter
from hcell import runfull
OFF=200
random.seed(int(sys.argv[3]))
C=Counter()
for trial in range(int(sys.argv[1])):
    w=[random.randint(0,1) for _ in range(int(sys.argv[2]))]
    s,r=runfull(w)
    M=-10**9
    for k in range(1,len(s)):
        reach,tape,p=s[k]
        M=max(M,reach+OFF)
        ones=[i for i in range(p,M+1) if tape[i]]
        g=[ones[i+1]-ones[i]-1 for i in range(len(ones)-1)]
        tail=M-ones[-1]
        ret = k+1<len(s)
        C[(k,tuple(g),tail,ret)]+=1
for (k,g,tail,ret),c in sorted(C.items(), key=lambda x:(x[0][0],-x[1]))[:200]:
    print(k,'R' if ret else '-',c,list(g),'+',tail)
