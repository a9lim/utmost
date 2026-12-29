# The T3 interior bounce on runs: L = left runs nearest first (head run includes the 1 1
# behind D), R = gap symbols 'w' (0, a wall), 'o' (1), 't' (2). Odd runs allowed (initial only).
import random, itertools
def rp(L,R):
    L=list(L); i=0
    while i<len(R) and R[i]!='w':
        if R[i]=='o':
            if L: L[0]+=2
            else: L=[2]
        else: L.insert(0,2)
        i+=1
    return L, R[i:]
def lp(c,L,acc):
    L=list(L)
    while True:
        if not L: return (([2],acc) if c==0 else None)
        r=L.pop(0); v=r-c; q,s=divmod(v,3)
        if s==0: return ((([L[0]+2]+L[1:]) if L else [2]), ['t']*q+acc)
        if s==1: acc=['o']+['t']*q+acc; c=0
        else: acc=['w']+['t']*(q+1)+acc; c=1
def step(L,R):
    L1,R1=rp(L,R)
    return lp(0,L1,R1[1:] if R1 else ['o'])
def clean(L,R):
    L1,R1=rp(L,R); return not R1 and L1 and all(x==4 for x in L1)
def settle(L,R,maxb=5000):
    for k in range(maxb):
        if clean(L,R): return 'c',k
        s=step(L,R)
        if s is None: return 'h',k
        L,R=s
    return '?',k
if __name__=='__main__':
    random.seed(5); cnt={}
    for t in range(40000):
        L=[random.randint(2,9)]+[random.randint(1,9) for _ in range(random.randint(0,5))]
        R=[random.choice('wot') for _ in range(random.randint(0,14))]
        k,_=settle(L,R); cnt[k]=cnt.get(k,0)+1
    print(cnt)
    # exhaustive small
    cnt={}
    for nl in range(1,4):
        for L in itertools.product(range(1,8),repeat=nl):
            if L[0]<2: continue
            for nr in range(0,8):
                for R in itertools.product('wot',repeat=nr):
                    k,_=settle(list(L),list(R)); cnt[k]=cnt.get(k,0)+1
    print(cnt)
