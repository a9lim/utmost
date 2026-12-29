# The bounce of T3 on interior states: left runs rho (nearest first, >= 1 each, separated by single
# 0s, blank beyond) and right gaps gam in {0,1,2} (the right word 1 0^g1 1 0^g2 1 ..., blank beyond).
import random, sys
from t3macro import bounce, trim
def to_cells(rho, gam):
    l=[]
    for i,r in enumerate(rho):
        l+= [1]*r + [0]
    w=[1]
    for z in gam: w+=[0]*z+[1]
    return trim(l), w
def bounce_rg(rho, gam):
    # right pass: tokens until a wall (0) or the end
    i=0
    while i<len(gam) and gam[i]!=0: i+=1
    tau=gam[:i]; wall = i<len(gam); rest=gam[i+1:] if wall else None
    # runs left to right
    runs=[ (rho[0] if rho else 0) + 2 ]
    for z in tau:
        if z==1: runs[-1]+=2
        else: runs.append(2)
    left = runs[::-1] + list(rho[1:])          # nearest first
    resid = rest if wall else [1]
    # left pass
    outs=[]; j=0; c=left[0]
    while True:
        outs.append([2]*(c//3)); k=c%3
        if k==0: return ('Z', left[j+1:], sum(outs[::-1],[])+resid, 'turn') if False else ('Z', left[j+1:], [g for o in outs[::-1] for g in o]+resid)
        nxt = left[j+1] if j+1<len(left) else 0
        if k==1:
            outs[-1]=[1]+outs[-1]
            if j+1>=len(left): return ('Z', [], [g for o in outs[::-1] for g in o]+resid)
            j+=1; c=nxt
        else:
            outs[-1]=[0,2]+outs[-1]
            if nxt==0: return ('halt',)
            j+=1; c=nxt-1
random.seed(9); bad=0; N=20000
for t in range(N):
    rho=[random.randint(1,9) for _ in range(random.randint(0,4))]
    gam=[random.choice((0,1,2)) for _ in range(random.randint(0,10))]
    a=bounce_rg(rho,gam)
    l,w=to_cells(rho,gam); b=bounce(l,w)
    if a[0]!=b[0]: bad+=1; print('kind', rho, gam, a, b) if bad<4 else None; continue
    if a[0]=='halt': continue
    la,wa=to_cells(a[1],a[2])
    if (trim(la),trim(wa))!=(trim(b[1]),trim(b[2])): bad+=1; print('diff', rho, gam, a, (b[1],b[2])) if bad<4 else None
print(N,'checked',bad,'bad')
