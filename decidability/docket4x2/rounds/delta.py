# delta-coordinate macro for H4 in R-empty mode. state: delta word (list), j.
# Z (c even): 0^c 1 a e tau -> 1^c a ~e tau ; j+=1
# S (c odd): 0^c 1 a e tau -> 1^(j-2) 0 0 1^(c+1) a ~e tau ; j=1 ; halt if j odd
import sys
from touched import round_
def dz(u): return [u[k]^u[k+1] for k in range(len(u)-1)]
def dstep(dl,j):
    c=0
    while dl[c]==0: c+=1
    a=dl[c+1]; e=dl[c+2]; tau=dl[c+3:]
    if c%2==0:
        return [1]*c+[a,1-e]+tau, j+1, 'Z'
    if j%2==1: return None,j,'H'
    return [1]*(j-2)+[0,0]+[1]*(c+1)+[a,1-e]+tau, 1, 'S'
def check(L,pad=40):
    # compare with real macro
    n=len(L); x={i:int(c) for i,c in enumerate(L)}; x[n]=0; x[n+1]=1; b=n-1; touch=[n]
    u=[int(c) for c in reversed(L)]+[0]*pad; dl=dz(u); j=1
    while True:
        nb,d,p=round_(x,b,touch)
        dl2,j2,kind=dstep(dl,j)
        if nb is None:
            assert kind=='H',(L,kind); return True
        b=nb
        ks=[i for i,v in x.items() if v]; lo=min(ks)
        ur=[x.get(i,0) for i in range(b,lo-pad//2,-1)]
        dr=dz(ur)
        assert dl2[:len(dr)-2]==dr[:len(dr)-2], (L, dl2[:30], dr[:30])
        dl,j=dl2,j2
if __name__=='__main__':
    import random, itertools
    for n in range(1,13):
        for bits in itertools.product([0,1],repeat=n-1):
            L=''.join(map(str,bits))+'1'; check(L)
    print('delta macro agrees')
