# H4 macro on (L, j, R): tape = L 0 1^j R, B on the last cell of L (=1), R empty or starts with 0.
# Implemented directly on a dict tape to avoid mistakes; prints reversed L (u) at each round.
import sys
def macro_round(x, b):
    r=b
    while x.get(r,0)==1: r-=1
    d=b-r
    x[r]=1; x[r-1]=1-x.get(r-1,0)
    k=1
    while x.get(r+2*k,0)==1: k+=1
    p=r+2*k
    for jj in range(r+1,p,2): x[jj]=1-x.get(jj,0)
    x[p]=1
    if x[p-1]==1: return None, d
    return p-2, d
def show(x,b):
    ks=[i for i,v in x.items() if v]; lo=min(ks); hi=max(ks)
    u=''.join(str(x.get(i,0)) for i in range(b,lo-1,-1))
    rest=''.join(str(x.get(i,0)) for i in range(b+1,hi+1))
    return u, rest
if __name__=='__main__':
    w=sys.argv[1]; b=int(sys.argv[2])
    x={i:int(c) for i,c in enumerate(w)}
    n=0
    while True:
        u,rest=show(x,b)
        nb,d=macro_round(x,b)
        print('%3d d=%d %s  %s  u=%s | %s'%(n,d,'Z' if d%2 else 'S', '', u, rest))
        n+=1
        if nb is None: print('halt'); break
        b=nb
