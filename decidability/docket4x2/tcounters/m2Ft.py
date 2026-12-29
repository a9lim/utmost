# F with a log of leaf events: (len(r), r if short, out)
import sys
sys.setrecursionlimit(1000000)
from m2F import strip
LOG=[]
def F(x, depth=0):
    x=strip(x)
    if not x: return ('E',None)
    if x[0]==1:
        if len(x)==1: out=(1,0,0,1)
        elif x[1]==0: out=strip((1,0,0,1)+x[2:])
        else: out=strip((1,0,0,0)+x[2:])
        LOG.append((len(x), x if len(x)<=8 else None, depth))
        return ('A',out)
    k=0
    while 1+k<len(x) and x[1+k]==1: k+=1
    if k>=1:
        if 1+k>=len(x): return ('E',None)
        T,v=F(x[2+k:],depth)
        if T=='E': return ('E',None)
        return ('A',strip((1,0)+(0,)*k+v))
    T,v=F(x[2:],depth)
    if T=='E': return ('E',None)
    if T=='D': return ('A',strip((1,0)+v))
    u=v[2:]
    LOG.append(('nest',len(u),depth))
    T2,v2=F(u,depth+1)
    if T2=='E': return ('E',None)
    return ('D',strip((0,0)+v2))
def s(w): return ''.join('1' if b else '.' for b in w)
if __name__=='__main__':
    x=tuple(int(c) for c in sys.argv[1])
    T,v=F(x)
    print(T, len(v)-len(x) if v else None)
    for e in LOG:
        if e[0]=='nest': print('  nest -> |u|=%d depth %d'%(e[1],e[2]))
        else: print('  leaf |r|=%d %s depth %d'%(e[0], s(e[1]) if e[1] else '', e[2]))
