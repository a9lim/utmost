import sys
from delta import dstep, dz
def trace(L,pad=60):
    u=[int(c) for c in reversed(L)]+[0]*pad; dl=dz(u); j=1; n=0
    while True:
        c=0
        while dl[c]==0: c+=1
        d2,j2,k=dstep(dl,j)
        if k!='Z':
            s=''.join(map(str,dl[:40]))
            print('%-2s J=%2d c=%d  delta=%s'%(k,j,c,s))
        if d2 is None: return
        dl,j=d2,j2
for L in sys.argv[1:]: print(L); trace(L)
