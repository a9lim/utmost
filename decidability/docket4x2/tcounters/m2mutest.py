import sys, random
from m2F import F, strip
def counts(w):
    w=strip(w); n=len(w)
    c00=sum(1 for i in range(n-1) if w[i]==0 and w[i+1]==0)
    ones=sum(w); runs=sum(1 for i in range(n) if w[i]==1 and (i==0 or w[i-1]==0))
    return c00,ones,runs,n
def make(a,b,c,d=0):
    def mu(w):
        c00,o,r,n=counts(w); return a*c00+b*o+c*r+d*n
    return mu
def walk(x,seen,mu,stat):
    x=strip(x)
    if x in seen or not x or x[0]==1: return
    seen.add(x)
    k=0
    while 1+k<len(x) and x[1+k]==1: k+=1
    if k>=1:
        if 1+k<len(x):
            z=strip(x[2+k:]); stat['suf']=min(stat.get('suf',9e9),mu(x)-mu(z)); walk(z,seen,mu,stat)
        return
    z=strip(x[2:]); stat['suf']=min(stat.get('suf',9e9),mu(x)-mu(z)); walk(z,seen,mu,stat)
    T,v=F(z)
    if T=='A':
        u=strip(v[2:]); d=mu(x)-mu(u)
        if d<stat.get('nest',9e9): stat['nest']=d; stat['ex']=(x,u)
        walk(u,seen,mu,stat)
def gen(rng,n):
    x=[]; mode=rng.random()
    while len(x)<n:
        if mode<0.3:
            x+=[0]*rng.randint(0,8); x+=[1 if rng.random()<0.7 else 0 for _ in range(rng.randint(1,6))]
        elif mode<0.6:
            x+=rng.choice([[1,0,0],[1,0],[1,1,0],[0,0],[1,1,1,0],[0,1],[1],[0]])
        elif mode<0.8:
            x.append(1 if rng.random()<rng.random() else 0)
        else:
            x+=rng.choice([[1,0,0],[1,0],[0,0,0],[1,1,0,1],[0,0]])
    return tuple(x[:n-1])+(1,)
if __name__=='__main__':
    a,b,c=map(float,sys.argv[1:4]); seed=int(sys.argv[4]); T=int(sys.argv[5]); L=int(sys.argv[6])
    mu=make(a,b,c); rng=random.Random(seed); stat={}
    for _ in range(T):
        x=gen(rng,rng.randint(L//2,L)); F.cache_clear(); walk(x,set(),mu,stat)
    ex=stat.get('ex')
    print('min suffix slack',stat.get('suf'),'min nest slack',stat.get('nest'))
    if ex and stat['nest']<=0: print(''.join(map(str,ex[0]))); print(''.join(map(str,ex[1])))
