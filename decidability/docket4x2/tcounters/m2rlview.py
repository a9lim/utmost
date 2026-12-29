import sys, random
from m2F import F, strip
def rl(w):
    # zero-run lengths and one-run lengths alternately: a1 b1 a2 b2 ...
    out=[]; i=0; n=len(w)
    while i<n:
        a=0
        while i<n and w[i]==0: a+=1; i+=1
        b=0
        while i<n and w[i]==1: b+=1; i+=1
        out.append((a,b))
    return ' '.join(('%d'%a if b==1 else '%d^%d'%(a,b)) for a,b in out)
def nests(x, out, depth=0):
    x=strip(x)
    if not x or x[0]==1: return
    k=0
    while 1+k<len(x) and x[1+k]==1: k+=1
    if k>=1:
        if 1+k<len(x): nests(x[2+k:],out,depth)
        return
    z=strip(x[2:]); nests(z,out,depth+1)
    T,v=F(z)
    if T=='A':
        u=strip(v[2:]); out.append((z,u)); nests(u,out,depth+1)
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1]))
    n=int(sys.argv[2])
    x=tuple(rng.choice((0,0,1)) for _ in range(n))+(1,)
    x=(0,)*int(sys.argv[3])+x
    out=[]; nests(x,out)
    print('x  ', rl(x), F(x)[0])
    for z,u in out:
        print('%3d %3d | %s\n        -> %s'%(len(z),len(u)-len(z),rl(z),rl(u)))
