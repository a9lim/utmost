import random, sys
exec(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'nret.py')).read().split("random.seed")[0])
from collections import Counter
random.seed(int(sys.argv[1])); L=int(sys.argv[2]); N=int(sys.argv[3])
inc=Counter(); ex={}
for it in range(N):
    R=[1,1]+[random.randint(0,1) for _ in range(L)]
    hist,res=run(R,6*L+400)
    if res!='D': continue
    n=len(hist); sufmin=[0]*n; m=10**9
    for i in range(n-1,-1,-1):
        m=min(m,hist[i][1]); sufmin[i]=m
    pts=[(t,p,hi) for (t,p,q,hi,_) in hist[:n-100] if q==3 and sufmin[t]==p and (t==0 or hist[t-1][1]==p-1)]
    for a,b in zip(pts,pts[1:]):
        d=(b[2]-b[1])-(a[2]-a[1])
        inc[d]+=1
        if d>=0 and (a[2]-a[1])>5: ex.setdefault(d,(''.join(map(str,R)),a,b))
print(sorted(inc.items()))
for d,v in ex.items(): print(d,v)
