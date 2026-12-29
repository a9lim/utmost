# test candidate fuel counts c(x) against X(x): report max X - c by length
import sys
from m2tab import G, words, R, s
def runs(w):
    out=[];i=0;n=len(w)
    while i<n:
        z=0
        while i<n and w[i]==0: z+=1;i+=1
        o=0
        while i<n and w[i]==1: o+=1;i+=1
        out.append((z,o))
    return out
cands = {
 'R': lambda x,r: len(r),
 'N2': lambda x,r: sum(1 for z,o in r if o>=2),
 'N2+last': lambda x,r: sum(1 for z,o in r if o>=2)+(1 if r and r[-1][1]==1 else 0),
 'odd1': lambda x,r: sum(1 for z,o in r if o%2==1),
 'Zodd': lambda x,r: sum(1 for j,(z,o) in enumerate(r) if j>0 and z%2==1),
 'Z1': lambda x,r: sum(1 for j,(z,o) in enumerate(r) if j>0 and z==1),
}
N=int(sys.argv[1])
for n in range(1,N+1):
    m={k:(-99,None) for k in cands}
    for x in words(n):
        X=G(x)[4]; r=runs(x)
        for k,f in cands.items():
            d=X-f(x,r)
            if d>m[k][0]: m[k]=(d,s(x))
    print(n, ' '.join('%s:%d %s'%(k,v[0],v[1]) for k,v in m.items()))
