import sys
exec(open('f13c.py').read().split('Nmax=int')[0])
Nmax=int(sys.argv[1]); C=int(sys.argv[2]); LCAP=int(sys.argv[3])
from collections import Counter
L={''}; hist=Counter(); worst=[]
for n in range(1,Nmax+1):
    cap=C+(Nmax-n); nl=set()
    for s in L:
        for a in ['zpphd','ppphdh']:
            out=N(s+a,cap)
            for t in out:
                d=cost(t)-cost(s); hist[(n,d)]+=1
                if d<=0: worst.append((n,s,a,t,d))
            nl|=out
    L=nl
for n in range(1,Nmax+1):
    print(n,sorted((d,c) for (m,d),c in hist.items() if m==n))
print(worst[:20])
