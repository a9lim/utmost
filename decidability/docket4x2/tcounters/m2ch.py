import sys, itertools, collections
from m2F import F, strip
def s(w): return ''.join('1' if b else '.' for b in w)
def chain(y):
    """u_0 = y; while u = 00x with F(x) A-type: u <- out F(x)[2:]. returns list of (u_j, G(x_j))"""
    u=strip(y); out=[]
    while len(u)>=2 and u[0]==0 and u[1]==0:
        x=strip(u[2:]); T,v=F(x)
        if T!='A': break
        g=len(v)-len(x); out.append((u,g))
        u=strip(v[2:])
    out.append((u,None))
    return out
if __name__=='__main__':
    y=tuple(int(c) for c in sys.argv[1])
    for u,g in chain(y): print('%3s %3d %s'%(g,len(u),s(u)))
