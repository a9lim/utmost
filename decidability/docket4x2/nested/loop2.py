from F import F
from Fedges import cells
from loop import leadzeros
import sys
def trace(y):
    while True:
        print('   ',cells(y),y)
        a=y[0]; z=y[1:]
        if a>=2:
            X=F([a-2]+z)
            if X is None: print('   H'); return
            y=[X[0]+1]+X[1:]; continue
        if a==1 and z:
            j=leadzeros(z)
            if j<len(z) and j%2==1:
                b=z[j]; rho=z[j+1:]
                T=F([b-1]+rho)
                if T is None: print('   H'); return
                y=[T[0]+(j+3)//2]+T[1:]; continue
        print('   exit',F(y)); return
for s in sys.argv[1:]:
    print(s); trace(eval(s))
