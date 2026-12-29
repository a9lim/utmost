# Graded growth certificate over window abstractions.
# Class = (Lw, Lb, q, s, Rw, Rb): Lw = tuple of the k cells left of the head (nearest first),
# Lb = 'blank'|'any' beyond them; same on the right. Z = greatest non-halting closed set of classes.
# Y_0 = all classes; Y_{j+1} = least set containing the successors of growth moves from Y_j
# (right moves from a class whose right half is blank: Rw all 0 and Rb blank), closed under
# ordinary steps (outside Z). Success at level b if growth moves from Y_b all land in Z.
import sys, itertools
from functools import lru_cache
def parse(spec):
    T={}
    for q,row in enumerate(spec.split('_')):
        for s in range(2):
            a=row[3*s:3*s+3]
            T[(q,s)]=None if a[0]=='-' else (int(a[0]),1 if a[1]=='R' else -1,ord(a[2])-65)
    return T
def norm(w,b):
    # canonical: if beyond is blank, trailing zeros of w are fine; keep as is
    return (w,b)
def succs(T,k,c):
    Lw,Lb,q,s,Rw,Rb=c
    a=T[(q,s)]
    if a is None: return None
    w,d,nq=a
    out=[]
    if d==1:
        nLw=(w,)+Lw[:-1]; dropped=Lw[-1]
        nLb=Lb if (Lb=='any' or dropped==0) else 'any'
        # if Lb blank and dropped==0: still blank beyond? cells beyond the window: dropped joins beyond
        if Lb=='blank' and dropped==0: nLb='blank'
        else: nLb='any'
        nh=Rw[0]
        for x,nb in ((((0,'blank'),) if Rb=='blank' else ((0,'any'),(1,'any'),(1,'blank')))):
            nRw=Rw[1:]+(x,)
            out.append((nLw,nLb,nq,nh,nRw,nb))
    else:
        nRw=(w,)+Rw[:-1]; dropped=Rw[-1]
        nRb='blank' if (Rb=='blank' and dropped==0) else 'any'
        nh=Lw[0]
        for x,nb in ((((0,'blank'),) if Lb=='blank' else ((0,'any'),(1,'any'),(1,'blank')))):
            nLw=Lw[1:]+(x,)
            out.append((nLw,nb,nq,nh,nRw,nRb))
    return out
def allclasses(k):
    for Lw in itertools.product((0,1),repeat=k):
        for Lb in ('blank','any'):
            for q in range(4):
                for s in (0,1):
                    for Rw in itertools.product((0,1),repeat=k):
                        for Rb in ('blank','any'):
                            yield (Lw,Lb,q,s,Rw,Rb)
def closedZ(T,k):
    Z=set(allclasses(k))
    ch=True
    while ch:
        ch=False
        for c in list(Z):
            ss=succs(T,k,c)
            if ss is None or any(x not in Z for x in ss): Z.discard(c);ch=True
    return Z
def growth(c,T):
    Lw,Lb,q,s,Rw,Rb=c
    a=T[(q,s)]
    return a is not None and a[1]==1 and Rb=='blank' and all(x==0 for x in Rw)
def run(spec,k,bmax,mirror=False):
    T=parse(spec)
    Z=closedZ(T,k)
    Y=set(c for c in allclasses(k) if c not in Z)
    for lvl in range(bmax+1):
        seeds=set()
        for c in Y:
            if growth(c,T):
                for x in succs(T,k,c):
                    if x not in Z: seeds.add(x)
        if not seeds: return lvl, len(Z)
        # least closure under ordinary steps
        Y2=set(seeds);todo=list(seeds)
        while todo:
            c=todo.pop()
            if growth(c,T): continue
            ss=succs(T,k,c)
            if ss is None: continue
            for x in ss:
                if x not in Z and x not in Y2: Y2.add(x);todo.append(x)
        Y=Y2
        print('  level',lvl+1,'size',len(Y),flush=True)
    return None,len(Z)
if __name__=='__main__':
    spec=sys.argv[1];k=int(sys.argv[2]);b=int(sys.argv[3])
    print(spec,'k',k,'->',run(spec,k,b))
