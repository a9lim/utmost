# macro C-walk for #24 on the set of 1-positions
def cwalk(S, x, maxsteps=10**6, visit=None, log=None):
    S=set(S); t=0
    while t<maxsteps:
        t+=1
        if visit and t>1 and visit(S,x): return 'V',S,x,t
        if x not in S:
            if not any(p>=x for p in S): return 'C-run',S,x,t
            if x+1 in S: S.discard(x+1); x=x+1
            else: S.add(x); x=x+2
        else:
            S.discard(x)
            left=[p for p in S if p<x]
            if not left: return 'C-carry',S,x,t
            y=max(left)
            if y==x-1: return 'H',S,x,t
            S.discard(y); S.add(y+1)
            if y-1 in S: S.discard(y-1); x=y
            else: x=y-2
        if log is not None: log.append((x,frozenset(S)))
    return 'T',S,x,t
def isvis(S,x):
    if any(p<x for p in S): return False
    if x in S: return False
    return [(x+i) in S for i in range(1,7)]==[False,False,True,False,False,False]
