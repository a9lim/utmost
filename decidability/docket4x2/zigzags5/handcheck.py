# Check the hand proof's decomposition of the cycle's Phi change (zigzags §17).
# Phi = I + S + c(Lambda); S = sum over blocks of 2n + 2[11 or in P].
# Claim (D): dS = sum(unit deltas) + d_turn + d_R1 with the per-event tables below.
import sys, collections
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__file__), '..', 'zigzags4'))
import measure as M
from wallmodel import toggle
PAD=60
def blocks_of(W,L,H):
    I=[(k,W[k]) for k in sorted(W) if L<k<H]
    return I, M.blocks(I)
def S(I,x):
    return sum(2*len(b)+(2 if (b[0][1]==1 or b[0][0]<x) else 0) for b in M.blocks(I))
def Iind(I): return 1 if I and I[0][1]==0 else 0
def blk_at(bl,p):
    for b in bl:
        if b[0][0]<=p<=b[-1][0]: return b
def run(Iin,H,x,st):
    L=0
    W={i:0 for i in range(L-PAD,L+1)}; W.update(dict(Iin)); W.update({i:0 for i in range(H,H+PAD)})
    I0,bl0=Iin,M.blocks(Iin)
    U0=[b for b in bl0 if b[0][0]>=x]
    units=[]; z=x
    # left sweep with unit deltas computed from the *initial* block structure
    while True:
        ks=sorted((k for k in W if k<z),reverse=True)
        y,yp=ks[0],ks[1]; f=y-yp; v=W[y]
        if v==1 and f>=2:
            units.append(('LB1',y,None)); del W[y]; W[y-1]=0; z=y-1; continue
        if v==0 and f==3:
            # b' = block whose right wall is y-3 in the current W (or sea)
            Lc,_,_=M.interior(W,-PAD,H+PAD)
            if y-3<=Lc: nb='sea'
            else:
                # size of the run of walls going left from y-3
                n=0; p=y-3
                while p in W and p>Lc: n+=1; p-=1
                nb=n
            units.append(('LC1',y,nb)); del W[y]; W[y-1]=1; z=y-3; continue
        break
    # turn
    Lc,_,_=M.interior(W,-PAD,H+PAD)
    sea = y<=Lc
    if v==1:
        # LB0: n = run length leftwards from y
        n=0;p=y
        while p in W and W[p]==1: n+=1; p-=1
        g=(y-n+1)-max(k for k in W if k<y-n+1)
        nbsea = (y-n+1-g)<=Lc
        turn=('LB0',n,g,nbsea)
        if n>=4: dt=-6
        elif n==3: dt=-8
        elif g>=3: dt=-2
        elif not nbsea: dt=-4
        else: dt=-6
        del W[y]; del W[y-1]; toggle(W,y-2,0); s=y+2
    elif f==1:
        if sea:
            turn=('sea',); dt=0
        else:
            n=0;p=y
            while p in W and W[p]==0 and p>Lc: n+=1; p-=1
            g=(y-n+1)-max(k for k in W if k<y-n+1)
            turn=('LC0',n,g)
            if n>=4: dt=-6
            elif n==3: dt=-8
            elif g>=3: dt=-2
            else: dt=-4
        del W[y]; del W[y-1]; toggle(W,y-2,1); s=y+1
    elif f==2: return
    else:
        g=f; nbsea=(y-g)<=Lc
        if g==4:
            nn=0;p=y-4
            while p in W and W[p]==1: nn+=1; p-=1
            turn=('LC1*',4,nn); dt=-2 if nn>=2 else -4
        elif g>=6: turn=('LC1*',6); dt=2
        else: turn=('LC1*',5,'sea' if nbsea else 'blk'); dt=-4 if nbsea else 0
        del W[y]; W[y-3]=0; toggle(W,y-4,0); s=y-1
    # unit deltas
    du=[]
    for i,(k,y_,nb) in enumerate(units):
        last=i==len(units)-1
        if k=='LB1': du.append(-4 if last else -2)
        else:
            if nb=='sea': du.append(0)
            elif nb==1: du.append(-4 if last else -2)
            else: du.append(-2 if last else 0)
    # right sweep
    ks=sorted(k for k in W if k>=s); dR=0; rsea=False
    for k in ks:
        if W[k]==1: del W[k]; W[k-2]=0
        else:
            if units: assert k==z, (k,z)
            del W[k]; x1=k+1
            if not units: dR=-2 if k<H else 0
            rsea = k>=H
            break
    L1,H1,I1=M.interior(W,-PAD,H+PAD)
    dS=S(I1,x1)-S(I0,x)
    pred=sum(du)+dt+dR
    st[('dS ok' if dS==pred else 'dS BAD', turn[0])]+=1
    if dS!=pred and st['shown']<5:
        st['shown']+=1; print('BAD',I0,H,x,units,turn,du,dt,dR,'dS',dS)
    dI=Iind(I1)-Iind(I0)
    p0=M.phi(0,H,I0,x); p1=M.phi(L1,H1,I1,x1)
    dc=(p1-p0)-dS-dI
    typ=('B' if sea else 'A') if units else ('D' if sea else 'C')
    st[(typ,'dPhi',p1-p0<=(-1 if L1<0 else 0))]+=1
    return
N,G=int(sys.argv[1]),int(sys.argv[2])
st=collections.Counter()
for mask in range(1,1<<(N-2)):
    I,R,rt=M.types(0,[2+i for i in range(N-2) if mask>>i&1])
    for g in range(2,G+1):
        if (g%2==1)!=(rt==0): continue
        for x in M.heads(0,R+g,I): run(I,R+g,x,st)
for k in sorted(st,key=str): print(k,st[k])
