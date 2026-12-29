import random
from mirror import round_, hd0, tl0
# TM on zipper exactly like Utmost: tape (left, head, right)
tab={(0,0):(0,'L',1),(0,1):None,(1,0):(1,'L',2),(1,1):(1,'L',1),(2,0):(1,'R',3),(2,1):(0,'R',3),(3,0):(1,'L',0),(3,1):(1,'R',2)}
def step(q,t):
    l,h,r=t
    a=tab[(q,h)]
    if a is None: return None
    w,d,q2=a
    if d=='L': return q2,(tl0(l),hd0(l),[w]+r)
    return q2,([w]+l,hd0(r),tl0(r))
for _ in range(20000):
    t=([random.randint(0,1) for _ in range(random.randint(0,8))],random.randint(0,1),[random.randint(0,1) for _ in range(random.randint(0,8))])
    exp=round_(t)
    q,c=1,t; first=True; res='?'
    for k in range(10000):
        s=step(q,c)
        if s is None: res=None; break
        q2,c2=s
        if q2==1 and q==0: res=c2; break
        q,c=q2,c2
    assert res==exp,(t,res,exp)
print('round == TM on zipper')
