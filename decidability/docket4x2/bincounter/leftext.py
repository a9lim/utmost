import sys, itertools, collections
from lexcheck import frontier_tapes
N=int(sys.argv[1])
c=collections.Counter(); ex=[]
for n in range(N+1):
    for bits in itertools.product('01',repeat=n):
        L=''.join(bits)
        if '1' not in L: continue
        o,r=frontier_tapes(L)
        lo=L.index('1'); k=0
        for i in range(1,len(o)):
            if o[i][3] < lo:
                k+=1; lo=o[i][3]
        c[(k,r)]+=1
        if k>=2 and len(ex)<10: ex.append((L,k,r,len(o)))
print(sorted(c.items())); print(ex)
