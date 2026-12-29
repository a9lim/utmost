import itertools, random
from t26phi import Phi, HALT
from t26F import cells
def mu(r):
    h=r[0] if r else -1
    return 2*cells(r)+8*(h==2)+5*(h==1)+2*(h>=4)
base={(),(1,),(2,)}
bad=0; n=0
for N in range(0,9):
    for r in itertools.product(range(0,8),repeat=N):
        if r and r[0]==3: continue
        if r in base: continue
        p=Phi(list(r))
        if p==HALT: continue
        n+=1
        if not mu(p)<mu(list(r)):
            bad+=1
            if bad<10: print('FAIL',r,p,mu(list(r)),mu(p))
random.seed(5)
for _ in range(200000):
    r=[random.choice([0,1,2,3,4,5,6,9,13]) for _ in range(random.randrange(1,30))]
    if r[0]==3 or tuple(r) in base: continue
    p=Phi(r)
    if p==HALT: continue
    n+=1
    if not mu(p)<mu(r): bad+=1
print('checked',n,'bad',bad)
