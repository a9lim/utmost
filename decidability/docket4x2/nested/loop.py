# E as a loop: count iterations of the nested case at the top level
from F import F
import random, collections
def leadzeros(s):
    j=0
    while j<len(s) and s[j]==0: j+=1
    return j
def loop_iters(y):
    it=0
    while True:
        a=y[0]; z=y[1:]
        if a>=2:
            X=F([a-2]+z)
            if X is None: return it,'H'
            y=[X[0]+1]+X[1:]; it+=1; continue
        if a==1 and z:
            j=leadzeros(z)
            if j<len(z) and j%2==1:
                b=z[j]; rho=z[j+1:]
                T=F([b-1]+rho)
                if T is None: return it,'H'
                y=[T[0]+(j+3)//2]+T[1:]; it+=1; continue
        r=F(y)
        return it,('H' if r is None else 'R')
random.seed(3)
c=collections.Counter(); ex={}
for trial in range(100000):
    m=random.randint(1,14)
    y=[random.choice([0,0,0,1,1,2,3,4,5,6,7,8]) for _ in range(m)]
    it,res=loop_iters(y)
    c[(it,res)]+=1
    ex.setdefault((it,res),y)
for k in sorted(c): print(k,c[k],ex[k])
