"""T13 0LB---_0LC0RD_1LD1LB_1RB1LA helpers."""
import random
# state: 0..3 = A..D ; (write, move, next)
T = {(0,0):(0,-1,1),(0,1):None,(1,0):(0,-1,2),(1,1):(0,1,3),
     (2,0):(1,-1,3),(2,1):(1,-1,1),(3,0):(1,1,1),(3,1):(1,-1,0)}
S='ABCD'
class M:
    def __init__(s,q,tape,p):
        s.q=q; s.t=dict(tape); s.p=p; s.steps=0; s.halted=False
    def step(s):
        a=T[(s.q,s.t.get(s.p,0))]
        if a is None: s.halted=True; return False
        w,d,q=a; s.t[s.p]=w; s.p+=d; s.q=q; s.steps+=1; return True
    def show(s,lo=None,hi=None):
        ks=[k for k,v in s.t.items() if v]+[s.p]
        lo=min(ks) if lo is None else lo; hi=max(ks) if hi is None else hi
        out=''
        for i in range(lo,hi+1):
            c=str(s.t.get(i,0))
            out+= f'[{c}]' if i==s.p else c
        return f'{S[s.q]}:{out}'
def from_str(q,left,head,right):
    t={}
    for i,c in enumerate(left[::-1]): t[-1-i]=c
    t[0]=head
    for i,c in enumerate(right): t[1+i]=c
    return M(q,t,0)

def az(l): return all(c==0 for c in l)
def p(l):
    # l in (01)* 0*
    while True:
        if az(l): return True
        if len(l)>=2 and l[0]==0 and l[1]==1: l=l[2:]; continue
        return False
def q(l):
    return az(l) or (len(l)>=1 and l[0]==1 and p(l[1:]))
def hd(l): return l[0] if l else 0
def lists(m):
    ks=[k for k,v in m.t.items() if v]+[m.p]
    lo=min(ks); hi=max(ks)
    left=[m.t.get(i,0) for i in range(m.p-1,lo-2,-1)]
    right=[m.t.get(i,0) for i in range(m.p+1,hi+2)]
    return left, m.t.get(m.p,0), right
def inN(m):
    l,h,r=lists(m); s=m.q
    if s==0: return False
    if s==1: return (h==1 and hd(l)==1 and p(l[1:]) and p(r)) or (h==0 and q(l) and q(r))
    if s==2: return (h==1 and p(l) and p(r)) or (h==0 and az(l) and hd(r)==0 and q(r[1:]))
    return h==0 and p(l) and q(r)
def rand_cfg(span,dens=0.5):
    t={}
    for i in range(-span//2, span-span//2):
        if random.random()<dens: t[i]=1
    return M(random.randint(0,3),t,random.randint(-span//2,span-span//2-1))
