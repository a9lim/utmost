# C-walk phases: print tape at each phase start (F = forward run of C0 steps, B = run of C1 steps)
import sys
from cwalk import isvis
def walk(S,x,maxsteps=10**6):
    S=set(S); t=0; ev=[]; mode=None
    while t<maxsteps:
        t+=1
        if t>1 and isvis(S,x): ev.append(('V',x,frozenset(S))); return ev
        if x not in S:
            if not any(p>=x for p in S): ev.append(('Crun',x,frozenset(S))); return ev
            if mode!='F': ev.append(('F',x,frozenset(S))); mode='F'
            if x+1 in S: S.discard(x+1); x=x+1
            else: S.add(x); x=x+2
        else:
            if mode!='B': ev.append(('B',x,frozenset(S))); mode='B'
            S.discard(x)
            left=[p for p in S if p<x]
            if not left: ev.append(('Ccarry',x,frozenset(S))); return ev
            y=max(left)
            if y==x-1: ev.append(('H',x,frozenset(S))); return ev
            S.discard(y); S.add(y+1)
            if y-1 in S: S.discard(y-1); x=y
            else: x=y-2
    return ev
def show(S,x,lo,hi):
    return ''.join(('[%d]'%(1 if i in S else 0)) if i==x else ('1' if i in S else '0') for i in range(lo,hi))
if __name__=='__main__':
    w=sys.argv[1]
    S={i for i,c in enumerate(w) if c=='1'}
    ev=walk(S,0)
    lo=-3; hi=max(max(S)+3, max(max(e[2]) for e in ev if e[2])+3)
    for m,x,S2 in ev: print('%-6s %4d '%(m,x)+show(S2,x,lo,hi))
