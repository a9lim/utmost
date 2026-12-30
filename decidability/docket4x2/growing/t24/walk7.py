# C-walk for #24. S = set of 1s, C at x.
def step(S,x):
    if x not in S:
        if not any(p>=x for p in S): return 'R'   # right runner
        if x+1 in S: S.discard(x+1); return x+1
        S.add(x); return x+2
    S.discard(x)
    left=[p for p in S if p<x]
    if not left: return 'L'
    y=max(left)
    if y==x-1: return 'H'
    S.discard(y); S.add(y+1)
    if y-1 in S: S.discard(y-1); return y
    return y-2
def show(S,x,lo,hi):
    return ''.join(('[%d]'%(1 if j in S else 0)) if j==x else ('1' if j in S else '0') for j in range(lo,hi+1))
def isvis(S,x):
    if any(p<x for p in S) or x in S: return False
    return [(x+i) in S for i in range(1,7)]==[False,False,True,False,False,False]
def visword(S,x):
    b=max(S); w=''.join('1' if i in S else '0' for i in range(x,b+1))
    k=0
    while w.startswith('00010',5*k): k+=1
    return k,w[5*k:]
def stretch(S,x,maxt=10**6,trace=False):
    S=set(S); t=0; mn=x; tr=[]
    while t<maxt:
        r=step(S,x); t+=1
        if isinstance(r,str): return r,S,x,mn,tr
        x=r; mn=min(mn,x)
        if trace: tr.append((x,frozenset(S)))
        if isvis(S,x): return 'V',S,x,mn,tr
    return 'T',S,x,mn,tr
def fromword(w,x0=0):
    return {x0+i for i,c in enumerate(w) if c=='1'}
