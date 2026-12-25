"""Classes of words by what appending or prepending cells adds to the round count.

usage: classes.py SPEC TESTLEN MAXLEN   (SPEC one of the machines of macro.py)

Two words u, u' are in one prefix class when N(uv) - N(u) = N(u'v) - N(u') for
every v up to TESTLEN; the suffix classes are the mirror image. The classes
are explored from the empty word up to MAXLEN and listed with their
successors on 0 and 1 when there are at most 24.
"""
import sys, itertools
from macro import MAPS, rounds
spec=sys.argv[1]; LU=int(sys.argv[2]); LV=int(sys.argv[3])
cache={}
def N(w):
    k=tuple(w)
    if k not in cache: cache[k]=rounds(spec,list(w),cap=200000)[0]
    return cache[k]
def words(L):
    for n in range(L+1):
        for w in itertools.product((0,1),repeat=n): yield tuple(w)
U=list(words(LU))
def sigR(v): return tuple(N(u+v)-N(v) for u in U)
def sigL(u): return tuple(N(u+v)-N(u) for v in U)
for name,sig,ext in (('right (suffix) classes',sigR,lambda v,x:(x,)+v),('left (prefix) classes',sigL,lambda u,x:u+(x,))):
    # explore classes by BFS from the empty word
    classes={}; reps=[]; queue=[()]
    classes[sig(())]=0; reps.append(())
    trans={}
    i=0
    while i<len(reps) and len(reps)<=60:
        w=reps[i]
        for x in (0,1):
            w2=ext(w,x)
            if len(w2)>LV: trans[(i,x)]=None; continue
            s=sig(w2)
            if s not in classes:
                classes[s]=len(reps); reps.append(w2)
            trans[(i,x)]=classes[s]
        i+=1
    print(name, len(reps), 'classes' + (' (cut off)' if len(reps)>60 else ''))
    if len(reps)<=24:
        for j,w in enumerate(reps):
            print('  ',j,''.join(map(str,w)) or 'e','->',trans.get((j,0)),trans.get((j,1)))
