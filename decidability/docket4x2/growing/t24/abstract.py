# abstract exploration of the C-walk with excursions SW(p) at the knowledge frontier as black boxes
# state: tape (dict pos->bit for pos < F; pos < LO are blank), F, C position
import sys
from collections import Counter
LO=-1000
class Res: pass
def get(tape,F,p):
    if p>=F: return None
    return tape.get(p,0)
def walk_concrete(tape,F,c,isvisit,maxsteps=10000):
    """run concrete steps; return ('SW',tape,F,c) when an excursion at the frontier starts,
       or terminal ('V',...), ('H',), ('Ccarry',), ('PV',...) possible visit"""
    tape=dict(tape)
    for _ in range(maxsteps):
        v=isvisit(tape,F,c)
        if v=='V': return ('V',tape,F,c)
        if v=='PV': return ('PV',tape,F,c)
        x=get(tape,F,c)
        if x is None:
            assert c==F
            return ('UNK',tape,F,c)
        if x==0:
            nx=get(tape,F,c+1)
            if nx is None:
                assert get(tape,F,c-1)==0, ('frontier start with 1 left', c)
                return ('SW',tape,F,c)
            if nx==1: tape[c+1]=0; c=c+1
            else: tape[c]=1; c=c+2
        else:
            tape[c]=0
            left=[p for p,b in tape.items() if b and p<c]
            if not left: return ('Ccarry',)
            y=max(left)
            if y==c-1: return ('H',)
            tape[y]=0; tape[y+1]=1
            if tape.get(y-1,0): tape[y-1]=0; c=y
            else: c=y-2
    return ('T',tape,F,c)
def sw_returns(tape,F,p):
    """abstract returns of SW(p): list of (label, tape, F, c)"""
    out=[]
    # b
    t=dict(tape); t[p]=0; t[p+1]=1; t[p+2]=0; out.append(('b',t,p+3,p-2))
    # a: C at p-1 ; tape p,p+1 =0, p+2=1, p+3=0
    t=dict(tape); t[p]=0; t[p+1]=0; t[p+2]=1; t[p+3]=0; out.append(('a',t,p+4,p-1))
    # c: carry from x' >= p: [p..x'] blank; y = nearest 1 < p
    for lab,FF in (('c0',p+1),('c1',p+2)):
        t=dict(tape); t[p]=0
        if FF==p+2: t[p+1]=0
        left=[q for q,b in t.items() if b and q<p]
        if not left: out.append((lab+'-carry',None,None,None)); continue
        y=max(left)
        # halt if y == x'-1: x' >= p, y <= p-2 (tape[p-1]=0) so no halt
        t[y]=0; t[y+1]=1
        if t.get(y-1,0): t[y-1]=0; c=y
        else: c=y-2
        out.append((lab,t,FF,c))
    return out
def explore(tape,F,c,isvisit,maxdepth,report,path=()):
    r=walk_concrete(tape,F,c,isvisit)
    if r[0]=='UNK':
        _,t,FF,p=r
        t1=dict(t); t1[p]=1
        explore(t1,FF+1,p,isvisit,maxdepth,report,path+((p,'u1'),))
        t0=dict(t); t0[p]=0
        # C at p on 0 with p+1 unknown: an excursion SW(p)
        r=('SW',t0,FF+1,p)
        # fall through with F=p+1 known 0 at p
        _,t,FF,p=r
        if len(path)>=maxdepth: report(('DEPTH',t,FF,p),path); return
        for lab,t2,F2,c2 in sw_returns(t,FF,p):
            if t2 is None: report((lab,),path+((p,'u0'+lab),)); continue
            explore(t2,F2,c2,isvisit,maxdepth,report,path+((p,'u0'+lab),))
        return
    if r[0]!='SW':
        report(r,path); return
    _,t,FF,p=r
    if len(path)>=maxdepth: report(('DEPTH',t,FF,p),path); return
    for lab,t2,F2,c2 in sw_returns(t,FF,p):
        if t2 is None: report((lab,),path+((p,lab),)); continue
        explore(t2,F2,c2,isvisit,maxdepth,report,path+((p,lab),))
