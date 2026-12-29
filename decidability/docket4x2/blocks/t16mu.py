import sys, itertools, random
sys.path.insert(0, __import__('os').path.dirname(__file__))
from t16phi import Phi, strip
C=[1,1,1,0,1,0]
def cells(R): return len(strip(R))
def mu(R):
    R=strip(R)
    if not R: return 0
    return len(R)+(3 if R[0]==0 else 0)
def halts_next(X):
    return Phi(X) is None
def check(R):
    R=strip(R)
    if not R: return 'base'
    P=Phi(R)
    if P is None: return 'halt'
    if halts_next(P): return 'halt2'
    # one C stripped if present (Phi(C+R)=C+Phi(R) lets the k-index absorb it)
    Rp = P[6:] if P[:6]==C or (P[:5]==C[:5] and len(P)==5) else P
    Rp=strip(Rp)
    if mu(Rp)<mu(R): return 'ok'
    return ('FAIL',R,P,Rp)
cnt={}
bad=[]
N=int(sys.argv[1])
for n in range(N+1):
    for R in itertools.product([0,1],repeat=n):
        r=check(list(R))
        k=r if isinstance(r,str) else 'FAIL'
        cnt[k]=cnt.get(k,0)+1
        if k=='FAIL' and len(bad)<10: bad.append(r)
random.seed(7)
for _ in range(300000):
    R=[random.randint(0,1) for _ in range(random.randint(1,60))]
    r=check(R); k=r if isinstance(r,str) else 'FAIL'
    cnt['rand_'+k]=cnt.get('rand_'+k,0)+1
    if k=='FAIL' and len(bad)<10: bad.append(r)
print(cnt); print(bad)
