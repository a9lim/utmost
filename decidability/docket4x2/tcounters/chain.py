# f(x) = beta(00x). Chain: while x = 00x' and f(x') = (A, 10u): f(x) = postC^2(f(u)); x <- u.
# h = growth of the inner call f(x') (stripped lengths). Growth of f(x0) = sum h + terminal growth.
import sys, itertools, random, collections
from m2v import V, strip
def f(x): return V('B', (0,0)+tuple(x))
def chain(x):
    x=strip(x); hs=[]; ws=[x]
    while len(x)>=2 and x[0]==0 and x[1]==0:
        xp=strip(x[2:]); r,v=f(xp)
        if r!='A': break
        v=tuple(v)+(0,)*(2-len(v)); assert v[:2]==(1,0), v
        h=len(strip(v))-(2+len(xp)); hs.append(h)
        x=strip(v[2:]); ws.append(x)
    return hs, ws
if __name__=='__main__':
    N=int(sys.argv[1]); mode=sys.argv[2] if len(sys.argv)>2 else 'all'
    pat=collections.Counter(); maxlen=0; mx=collections.Counter()
    def words():
        if mode=='all':
            for n in range(1,N+1):
                for w in itertools.product((0,1),repeat=n):
                    if w[-1]: yield w
        else:
            random.seed(int(mode))
            for _ in range(20000):
                n=random.randint(10,N); x=[]
                while len(x)<n:
                    x+=[0]*random.randint(0,8); x+=[1 if random.random()<0.7 else 0 for _ in range(random.randint(1,6))]
                yield tuple(x[:n-1])+(1,)
    for w in words():
        hs,ws=chain(w)
        if len(hs)>maxlen: maxlen=len(hs); print('longest', len(hs), ''.join(map(str,w)), hs)
        for a,b in zip(hs,hs[1:]): pat[(a,b)]+=1
        for h in hs: mx[h]+=1
    print('h counts', sorted(mx.items()))
    print('consecutive (h_j, h_j+1):', sorted(pat.items()))
