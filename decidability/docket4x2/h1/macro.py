# H1 C-macro: C at p, reading (T[p],T[p+1]).
#  01 -> 10, p+=2 (4 steps... C,D)   11 -> 10, p-=1   10 -> halt   00 -> 11, B walks left from p-1 to first 0 x, T[x]=1, p=x-1
import random
from tm import TAB
def tm_steps_to_C(T,h,q,maxs):
    # run TM until state C; return (T,h,steps) or None if halts
    for s in range(maxs):
        if q==2: return T,h,s
        act=TAB[(q,T.get(h,0))]
        if act is None: return None
        w,d,q2=act; T[h]=w; h+= -1 if d=='L' else 1; q=q2
    raise Exception('fuel')
def macro_step(T,p):
    a=T.get(p,0); b=T.get(p+1,0)
    if (a,b)==(0,1): T[p]=1; T[p+1]=0; return p+2,'1'
    if (a,b)==(1,1): T[p]=1; T[p+1]=0; return p-1,'2'
    if (a,b)==(1,0): return None,'H'
    T[p]=1; T[p+1]=1; x=p-1
    while T.get(x,0)==1: x-=1
    T[x]=1; return x-1,'4'
def check(trials=3000):
    for t in range(trials):
        n=random.randint(1,25)
        T={i:random.randint(0,1) for i in range(n)}
        p=random.randint(-2,n+2)
        T1=dict(T); T2=dict(T)
        for it in range(200):
            # TM from C at p until next C
            # one step of TM: run from (C,p) with at least 1 step
            r=None
            q=2; h=p
            act=TAB[(q,T1.get(h,0))]
            w,d,q2=act; T1[h]=w; h+= -1 if d=='L' else 1; q=q2
            res=tm_steps_to_C(T1,h,q,10**5)
            p2,k=macro_step(T2,p)
            if res is None or p2 is None:
                assert res is None and p2 is None, (T,p,it)
                break
            T1,h,_=res
            assert h==p2, (T,p,it,h,p2)
            assert {k:v for k,v in T1.items() if v}=={k:v for k,v in T2.items() if v}
            p=p2
    print('ok')
if __name__=='__main__': check()
