"""T22 1LB---_1LC0RC_0RD0LA_0RB1RB: helpers (absolute tapes, A visits, cycles).
A config at an A visit: (L, R) nearest first, A on a slot (0 with 0 to its right)."""
import sys, random
sys.path.insert(0, '../zigzags2')
from m22 import cycle
def split(L):
    for i in range(len(L)-1):
        if L[i]==1 and L[i+1]==1: return i
    return None
def trim(l):
    l=list(l)
    while l and l[-1]==0: l.pop()
    return l
def absw(L,R,b):
    """tape from barrier (exclusive) to last 1, head index"""
    x=L[:b]
    w=list(reversed(x))+[0]+trim(R)
    return w, len(x)
def s(w,h=None):
    t=''.join('1' if v else '.' for v in w)
    if h is not None: t=t[:h]+'['+t[h]+']'+t[h+1:]
    return t
def run_phase(L,R,maxc=100000,cb=None):
    b=split(L); tail=L[b:]; c=0
    while c<maxc:
        if cb: cb(c,L,R)
        m=cycle(L,R)
        if m[0]=='halt': return 'halt',c
        L,R=m[1],m[2]; c+=1
        bb=split(L)
        if bb is None or len(L)-bb!=len(tail) or L[bb:]!=tail: return 'end',c
    return 'long',c
def rand_phase(n, rng):
    x=[rng.randint(0,1) for _ in range(rng.randint(0,n))]
    y=[]
    for v in x:
        if v==1 and y and y[-1]==1: v=0
        y.append(v)
    if y and y[-1]==1: y[-1]=0
    L=y+[1,1]
    R=[0]+[rng.randint(0,1) for _ in range(rng.randint(0,n))]
    return L,R
