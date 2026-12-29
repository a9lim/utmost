import random, sys
from m22 import cycle
from phases import split, w_of, ext, fmt
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); N=int(sys.argv[3])
best=[]; ratio=0; worst=None; maxcyc=0
for t in range(N):
    x=[random.randint(0,1) for _ in range(random.randint(0,n))]
    y=[]
    for v in x:
        if v==1 and y and y[-1]==1: v=0
        y.append(v)
    if y and y[-1]==1: y[-1]=0
    L=y+[1,1]+[random.randint(0,1) for _ in range(3)]
    R=[0]+[random.randint(0,1) for _ in range(random.randint(0,n))]
    tail=L[len(y):]
    b=split(L); w,h=w_of(L,R,b); E0=ext(w,h); Z0=sum(1 for v in w[:E0] if v==0); O0=E0-Z0
    Emax=E0; c=0
    for c in range(20000):
        m=cycle(L,R)
        if m[0]=='halt': break
        L2,R2=m[1],m[2]
        if len(L2)<len(tail) or L2[len(L2)-len(tail):]!=tail or split(L2)!=len(L2)-len(tail): break
        b2=split(L2); w2,h2=w_of(L2,R2,b2); Emax=max(Emax,ext(w2,h2)); L,R=L2,R2
    maxcyc=max(maxcyc,c)
    d=Emax-E0
    best.append((d,E0,Z0,O0))
best.sort(reverse=True)
print('max cycles',maxcyc)
print('top growth (d,E0,Z0,O0):',best[:8])
print('max d/E0',max(d/E0 for d,E0,Z0,O0 in best if E0>0),' max d/Z0',max(d/max(Z0,1) for d,E0,Z0,O0 in best), ' max (d-2*Z0)',max(d-2*Z0 for d,E0,Z0,O0 in best))
