from F import F
from Fedges import cells
from loop import leadzeros
import random, collections
def seqs(y):
    out=[y]
    while True:
        a=y[0]; z=y[1:]
        if a>=2:
            X=F([a-2]+z)
            if X is None: return out,'H'
            y=[X[0]+1]+X[1:]; out.append(y); continue
        if a==1 and z:
            j=leadzeros(z)
            if j<len(z) and j%2==1:
                b=z[j]; rho=z[j+1:]
                T=F([b-1]+rho)
                if T is None: return out,'H'
                y=[T[0]+(j+3)//2]+T[1:]; out.append(y); continue
        return out, ('H' if F(y) is None else 'R')
random.seed(5)
c=collections.Counter(); shown=0
for trial in range(200000):
    m=random.randint(1,14)
    y=[random.choice([0,0,0,1,1,2,3,4,5,6,7,8]) for _ in range(m)]
    out,res=seqs(y)
    ds=[cells(out[i+1])-cells(out[i]) for i in range(len(out)-1)]
    for i,d in enumerate(ds):
        if d>=0:
            rest=ds[i+1:]
            c[(d,len(rest),res)]+=1
            if shown<12: shown+=1; print([ (cells(o),o) for o in out[max(0,i-1):i+3]], res)
print(c)
