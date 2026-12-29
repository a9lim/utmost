"""Test mu = A*|Y| + c(front) on 00-keeping visits of #34; Y = word after [2, 6^k]."""
import sys, random, collections, itertools
from vis import *
from pairs import c00
from dk import prefix
def Y(w):
    rs=runs(w); k=prefix(rs); return rs[1+k:], len(w)-3-7*k
def gen(N,R,seed):
    random.seed(seed); P=[]
    for n in range(N+1):
        for bits in itertools.product('01',repeat=n):
            w='110'+''.join(bits)
            if n and w.endswith('0'): continue
            P.append(w)
    for t in range(R):
        n=random.randint(10,50)
        w='110'+''.join(random.choice(['1','1','10','110','11','0','1110']) for _ in range(n)); P.append(w.rstrip('0'))
    return P
def pairs_from(words):
    out=[]
    for w in words:
        while True:
            r=nextvisit(w)
            if r[0]!='V': break
            w2=r[1]
            if c00(w2)==c00(w): out.append((w,w2))
            w=w2
    return out
if __name__=='__main__':
    P=pairs_from(gen(int(sys.argv[1]),int(sys.argv[2]),1))
    print(len(P),'pairs')
    # group by Y's first run class and the delta of |Y|
    tab=collections.defaultdict(collections.Counter)
    for a,b in P:
        ya,la=Y(a); yb,lb=Y(b)
        f=ya[0] if ya else None
        fb=yb[0] if yb else None
        tab[(f if f is not None and f<=12 else ('big',f%4) if f else None)][(lb-la, fb if fb is None or fb<=12 else ('big',fb%4))]+=1
    for f in sorted(tab,key=str):
        print(f, dict(tab[f]))
