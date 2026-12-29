import sys, collections
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__file__), '..', 'zigzags4'))
import measure as M
from wallmodel import right_sweep, toggle
PAD=60
def gen(N,G):
    for mask in range(1,1<<(N-2)):
        I,R,rt=M.types(0,[2+i for i in range(N-2) if mask>>i&1])
        for g in range(2,G+1):
            if (g%2==1)!=(rt==0): continue
            H=R+g
            for x in M.heads(0,H,I): yield I,H,x
def core(L,H,I,x):
    if not I: return 0
    bl=M.blocks(I); t=1 if I[0][1]==0 else 0
    for b in bl: t+=2*len(b)+(2 if (b[0][1]==1 or b[0][0]<x) else 0)
    return t
def cterm(L,H,I,x): return M.phi(L,H,I,x)-core(L,H,I,x)
def mkW(I,L,H):
    W={i:0 for i in range(L-PAD,L+1)}; W.update(dict(I)); W.update({i:0 for i in range(H,H+PAD)}); return W
def info(Iin,H,x):
    W=mkW(Iin,0,H)
    res,ev=M.left_sweep(W,x)
    if res[0]=='halt': return None
    x1=right_sweep(W,res[1])
    L1,H1,I1=M.interior(W,-PAD,H+PAD)
    units=[e for e in ev if e[0] in ('LB1','LC1')]; turn=ev[-1]
    sea = turn[0]=='LC0' and L1<0
    typ=('B' if sea else 'A') if units else ('D' if sea else 'C')
    Ue=not any(k>=x for k,_ in Iin)
    I0=1 if Iin[0][1]==0 else 0; I1v=1 if I1 and I1[0][1]==0 else 0
    return dict(typ=typ,units=units,turn=turn,Ue=Ue,rsea=H1!=H,dI=I1v-I0,dc=cterm(L1,H1,I1,x1)-cterm(0,H,Iin,x),
                F=Iin[0][1],j=len(units),dphi=M.phi(L1,H1,I1,x1)-M.phi(0,H,Iin,x),empty=not I1,after=(L1,H1,I1,x1))
def pic(L,H,I,x):
    line=['.']*(H-L+1)
    for k,v in I: line[k-L]='+' if v else 'o'
    line[0]='|'; line[-1]='|'; xi=x-L
    return ''.join(line[:xi])+'^'+''.join(line[xi:])
def turninfo(Iin,H,x):
    """replay the left sweep; return (kind, n, g, neighbor) of the turn at the moment it happens."""
    W=mkW(Iin,0,H); z=x
    while True:
        ks=sorted((k for k in W if k<z),reverse=True)
        y,yp=ks[0],ks[1]; f=y-yp; v=W[y]
        Lc,_,_=M.interior(W,-PAD,H+PAD)
        if v==1 and f>=2: del W[y]; W[y-1]=0; z=y-1; continue
        if v==0 and f==3: del W[y]; W[y-1]=1; z=y-3; continue
        if y<=Lc: return ('sea',)
        n=0;p=y
        while p in W and W[p]==v and p>Lc: n+=1; p-=1
        left=max(k for k in W if k<y-n+1); g=(y-n+1)-left
        nb='sea' if left<=Lc else 'blk'
        kind={1:'LB0',0:'LC0'}[v] if n>=2 else ('LC1*' if g>=4 else 'halt')
        return (kind,n,g,nb)
