"""A minimal linear representation of one machine's round count over the rationals.

usage: linrep.py SPEC [MAXLEN]   (SPEC one of the machines of macro.py)
"""
import sys, itertools
from macro import MAPS, rounds
from fractions import Fraction as F
spec=sys.argv[1]; L=int(sys.argv[2]) if len(sys.argv)>2 else 5
cache={}
def N(w):
    k=tuple(w)
    if k not in cache: cache[k]=rounds(spec,list(w),cap=200000)[0]
    return cache[k]
def words(L):
    for n in range(L+1):
        for w in itertools.product((0,1),repeat=n): yield tuple(w)
W=list(words(L))
# greedy basis of prefixes (rows) in shortlex order
def rowvec(u): return [F(N(u+v)) for v in W]
basis=[]; vecs=[]
def indep(v, vecs):
    # gaussian elimination test
    M=[list(x) for x in vecs]+[list(v)]
    r=0
    for c in range(len(v)):
        p=None
        for i in range(r,len(M)):
            if M[i][c]!=0: p=i;break
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]/M[r][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        r+=1
    return r==len(M)
for u in W:
    v=rowvec(u)
    if indep(v,vecs): basis.append(u); vecs.append(v)
print('prefix basis:', [''.join(map(str,u)) or 'e' for u in basis])
def coords(v):
    # solve sum c_i vecs_i = v
    n=len(vecs); M=[[vecs[i][c] for i in range(n)]+[v[c]] for c in range(len(v))]
    r=0; piv=[]
    for c in range(n):
        p=None
        for i in range(r,len(M)):
            if M[i][c]!=0: p=i;break
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        M[r]=[x/M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
    return [M[i][n] for i in range(n)]
for x in (0,1):
    print('mu(%d): row for prefix u = coordinates of u.%d in the basis'%(x,x))
    for u in basis:
        print('  ', ''.join(map(str,u)) or 'e', '->', [str(c) for c in coords(rowvec(u+(x,)))])
print('values N(u):', [N(u) for u in basis])
