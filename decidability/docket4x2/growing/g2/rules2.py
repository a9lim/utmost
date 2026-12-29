import sys, re; sys.path.insert(0,'.')
from tm import *
from vmap import strip_prefix, split, visits
def runs(x): return [len(r) for r in x.split('0')]
def word(rs): return '0'.join('1'*r for r in rs)
def nextvisit(rs, k=2):
    P='110'+'1111110'*k
    vs=visits('B:[0]'+P+word(rs))
    nxt=vs[1]
    if nxt in('HALT','CLOSED'): return nxt[0]
    q,l,h,r=split(nxt)
    if q=='D': return 'D'
    kb,xb=strip_prefix(r)
    return '%+d:%s'%(kb-k, ','.join(map(str,runs(xb))))
if __name__=='__main__':
    for rs in eval(sys.argv[1]):
        print(rs,'->',nextvisit(rs))
