# exact round of T17 from Can S Y (C on first cell of runs Y, left 0 0 S), via the macro
# (C pass on runs, A pass tokens), checked against the raw machine.
import random
from adv import cells, runs, psi, cpass
T = {(0,0):(1,-1,0),(0,1):(0,-1,1),(1,0):(0,-1,2),(1,1):None,
     (2,0):(0,1,0),(2,1):(1,1,3),(3,0):(1,-1,3),(3,1):(0,1,2)}
def apass(l):
    """l nearest first. returns ('halt',)|('esc',)|('turn', Srest, ts)"""
    ts=[]; i=0
    while True:
        if i>=len(l): return ('esc',)
        if l[i]==0: ts.append(False); i+=1; continue
        if i+1>=len(l): return ('esc',)
        if l[i+1]==1: return ('halt',)
        if i+2>=len(l): return ('esc',)
        if l[i+2]==0: ts.append(True); i+=3; continue
        return ('turn', l[i+3:], ts)
def blkrev(k): return [0]+[0,1]*k
def macro_round(S, Y):
    r = cpass(list(Y), Y[0])
    if r[0] in ('esc','cyc'): return (r[0],)
    _, i, m, ks, x, R = r
    g = x is None
    if x is None: x = 0
    l = [x] + blkrev(m)
    for k in reversed(ks): l += blkrev(k)
    l += [0,0] + S
    a = apass(l)
    if a[0] != 'turn': return (a[0], g)
    Srest, ts = a[1], a[2]
    return ('can', g, Srest, runs([1] + psi(ts, R)))
def raw_round(S, Y, fuel=100000):
    t={}; o=len(S)+2
    for i,v in enumerate(S): t[o-3-i]=v
    t[o-1]=0; t[o-2]=0
    c=cells(list(Y))
    for i,v in enumerate(c): t[o+i]=v
    hi=o+len(c)-1; pos=o; q=2; prev=[]
    lo=-1
    for step in range(fuel):
        s=t.get(pos,0)
        if step>0 and q==2 and s==1 and len(prev)>=8 and prev[-8][0]==0 and prev[-8][2]==1 and prev[-7][0]==1 and prev[-7][2]==0 and prev[-6][0]==2 and prev[-6][2]==1:
            rhi=max([i for i,v in t.items() if v==1])
            Sr=[t.get(j,0) for j in range(pos-3, lo-1, -1)]
            while Sr and Sr[-1]==0: Sr.pop()
            return ('can', max(rhi,hi)>hi, Sr, runs([t.get(j,0) for j in range(pos, rhi+1)]))
        a=T[(q,s)]
        if a is None: return ('halt', None)
        prev.append((q,pos,s)); w,d,q2=a; t[pos]=w; pos+=d; q=q2
        if pos<lo: return ('esc',None)
        if pos>hi+10: return ('escR',None)
    return ('fuel',None)
if __name__=='__main__':
    random.seed(1); bad=0; cnt={}
    for it in range(20000):
        n=random.randint(1,6); Y=[random.randint(0,6) for _ in range(n)]; Y[0]=max(Y[0],1); Y[-1]=max(Y[-1],1)
        S=[random.randint(0,1) for _ in range(random.randint(0,12))]
        while S and S[-1]==0: S.pop()
        a=macro_round(S,Y); b=raw_round(S,Y)
        key=a[0]; cnt[key]=cnt.get(key,0)+1
        ok = True
        if a[0]=='can':
            Sm = a[2][:]
            while Sm and Sm[-1]==0: Sm.pop()
            ok = b[0]=='can' and b[1]==a[1] and b[3]==a[3] and b[2]==Sm
        elif a[0]=='halt': ok = b[0]=='halt'
        else: ok = b[0] in ('esc','escR','fuel')
        if not ok:
            bad+=1
            if bad<5: print('MISMATCH',S,Y,a,b)
    print('bad',bad,cnt)
