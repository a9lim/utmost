import sys, itertools, collections
from visits import visits
N=int(sys.argv[1])
res=collections.Counter(); nv=collections.Counter(); best=[]
for n in range(0,N+1):
    for bits in itertools.product('01',repeat=n):
        L=''.join(bits)
        o,r=visits(L,10**6,cap=2*10**6)
        res[r.split('@')[0]]+=1
        nv[len(o)]+=1
        best.append((len(o),L,r))
best.sort(reverse=True)
print(res)
print(sorted(nv.items()))
for b in best[:25]: print(b)
