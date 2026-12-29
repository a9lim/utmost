# The V-model is autonomous in V: the head never matters (V[:h] has no walls), the bounce
# rewrites the maximal wall-free prefix X of V = X 0 R as F(X) R (or X -> F(X) 1 with no wall).
import itertools, sys
from functools import lru_cache
def F(X):
    # carry pass on wall-free X (list starting with 2); returns list or None (halt)
    segs=[]
    for i,x in enumerate(X):
        if x==2: segs.append([i,0])
        else: segs[-1][1]+=1
    out=[]; carry=0; j=len(segs)-1
    while True:
        n=segs[j][1]; c=2+2*n-carry; q,s=divmod(c,3)
        if s==0:
            left=list(X[:segs[j][0]])+[1] if j>0 else [2]
            return left+[2]*q+out
        if s==1:
            out=[1]+[2]*q+out; carry=0
            if j==0: return [2]+out
        else:
            out=[0]+[2]*(q+1)+out; carry=1
            if j==0: return None
        j-=1
calls=[]
@lru_cache(maxsize=None)
def res(X):
    # resolve X 0 R: returns ('h',steps,maxlen) or ('e',Y,steps,maxlen) with Y wall-free; R untouched
    W=F(list(X))
    if W is None: return ('h',1,len(X))
    steps=1; ml=len(X)
    while 0 in W:
        i=W.index(0); Z=tuple(W[:i])
        r=res(Z)
        ml=max(ml,r[-1])
        if r[0]=='h': return ('h',steps+r[1],ml)
        steps+=r[2]; W=list(r[1])+W[i+1:]
    return ('e',tuple(W),steps,ml)
if __name__=='__main__':
    sys.setrecursionlimit(100000)
    L=int(sys.argv[1])
    worst={}
    for n in range(1,L+1):
        grow=-99; mlrel=-99; ex=None; st=0
        for w in itertools.product((1,2),repeat=n-1):
            X=(2,)+w
            r=res(X)
            if r[0]=='e':
                g=len(r[1])-n
                if g>grow: grow=g; ex=X
            mlrel=max(mlrel,r[-1]-n); st=max(st,r[-2] if r[0]=='e' else r[1])
        print(n,'max growth',grow,''.join(map(str,ex)) if ex else '-','max call len - |X|',mlrel,'max steps',st)
