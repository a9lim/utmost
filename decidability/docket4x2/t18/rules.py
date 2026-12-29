# two-stack macro model of T18; verify against the real machine
import random
from sim import parse,T18
def macro_run(c, mode, p, maxn=10**6):
    c=dict(c); trace=[]
    for n in range(maxn):
        trace.append((mode,p))
        g=lambda i:c.get(i,0)
        if mode=='C':
            if all(v==0 for i,v in c.items() if i>=p): return 'escR',c,trace
            a,b=g(p),g(p+1)
            if a==0: c[p+1]=1-b; p+=2
            elif b==1: c[p]=0;c[p+1]=0; p-=1
            else: c[p+1]=1; mode='A'; p-=1
        else:
            if all(v==0 for i,v in c.items() if i<=p): return 'escL',c,trace
            if g(p)==0: c[p]=1; p-=1
            elif g(p-1)==1: return 'halt',c,trace
            elif g(p-2)==1: c[p-1]=1; c[p]=0; p-=3
            else: c[p-1]=1; c[p]=0; mode='C'
    return 'run',c,trace
def real_run(c,q,p,maxs=10**6):
    T=parse(T18); c=dict(c)
    for s in range(maxs):
        h=c.get(p,0)
        if q==0 and h==0 and all(v==0 for i,v in c.items() if i<p): return 'escL',c
        if q in (2,3) and h==0 and all(v==0 for i,v in c.items() if i>p): return 'escR',c
        a=T[(q,h)]
        if a is None: return 'halt',c
        w,d,nq=a; c[p]=w; p+=d; q=nq
    return 'run',c
if __name__=='__main__':
    random.seed(5); bad=0
    for t in range(3000):
        L=random.randint(1,30); c={i:random.randint(0,1) for i in range(L)}
        mode=random.choice('AC'); p=random.randint(-2,L+1)
        r1,c1,_=macro_run(c,mode,p)
        r2,c2=real_run(c,0 if mode=='A' else 2,p)
        n1={i for i,v in c1.items() if v}; n2={i for i,v in c2.items() if v}
        if r1!=r2: bad+=1; print('mismatch',r1,r2)
    print('bad',bad)
