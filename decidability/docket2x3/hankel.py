"""Rank of the Hankel matrix of the round count of each machine in macro.py.

usage: hankel.py   (ranks over all words up to half-length 3, 4, 5, 6)
"""
import sys, itertools
from macro import MAPS, rounds
from fractions import Fraction
def rank(M):
    M=[[Fraction(x) for x in r] for r in M]; r=0
    rows=len(M); cols=len(M[0])
    for c in range(cols):
        p=None
        for i in range(r,rows):
            if M[i][c]!=0: p=i;break
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(rows):
            if i!=r and M[i][c]!=0:
                f=M[i][c]/M[r][c]
                M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        r+=1
        if r==rows: break
    return r
def words(L):
    for n in range(L+1):
        for w in itertools.product((0,1),repeat=n): yield list(w)
for spec in MAPS:
    cache={}
    def N(w):
        k=tuple(w)
        if k not in cache: cache[k]=rounds(spec,w,cap=200000)[0]
        return cache[k]
    out=[]
    for L in (3,4,5,6):
        P=list(words(L)); 
        H=[[N(u+v) for v in P] for u in P]
        out.append(rank(H))
    mx=max(cache.values())
    print(spec, 'Hankel ranks by max half-length 3..6:', out, 'max rounds', mx)
