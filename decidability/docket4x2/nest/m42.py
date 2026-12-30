#!/usr/bin/env python3
"""m42.py: #42 `0LB---_0RC0LD_1RB0LA_1LB0LC` reflected (frontier right): excursions as f_A..f_D.

Reflected table: A0 0RB, A1 halt, B0 0LC, B1 0RD, C0 1LB, C1 0RA, D0 1RB, D1 0RC. Wall at cell 0,
word at cells 1.., entry at cell 1 in any state (all four are entered by right moves). Every
excursion exits in B or C, B iff the word's first cell is then 1. With N(u) = (not u0)·u:
  fA(0v) = N fB(v)          fA(1v) halts
  fB(0v) = 0v               fB(1v) = N fD(v)
  fC(0v) = 1v               fC(1v) = N fA(v)
  fD(1v) = N fC(v)          fD(0v) = N fA(fB v) if fB(v) starts with 0, N fD(fB v) if with 1
"""
import sys, itertools
sys.setrecursionlimit(100000)
T = {('A',0):(0,1,'B'), ('A',1):None, ('B',0):(0,-1,'C'), ('B',1):(0,1,'D'),
     ('C',0):(1,-1,'B'), ('C',1):(0,1,'A'), ('D',0):(1,1,'B'), ('D',1):(0,1,'C')}
def strip(w):
    w=list(w)
    while w and w[-1]==0: w.pop()
    return tuple(w)
def tm_exc(q, w, fuel=10**7):
    tape = {i+1: x for i, x in enumerate(w)}; p = 1; t = 0
    while p >= 1:
        a = T[(q, tape.get(p, 0))]
        if a is None: return ('halt', None)
        tape[p] = a[0]; p += a[1]; q = a[2]; t += 1
        if t > fuel: return ('fuel', None)
    n = max([i for i, x in tape.items() if x] + [0])
    return (q, tuple(tape.get(i, 0) for i in range(1, n+1)))
H = 'halt'
def N(u):
    if u is H: return H
    u0 = u[0] if u else 0
    return strip((1-u0,)+u)
def hd(w): return w[0] if w else 0
def tl(w): return w[1:]
def fA(w):
    if hd(w)==1: return H
    return N(fB(tl(w)))
def fB(w):
    if hd(w)==0: return strip(w)
    return N(fD(tl(w)))
def fC(w):
    if hd(w)==0: return strip((1,)+tl(w))
    return N(fA(tl(w)))
def fD(w):
    if hd(w)==1: return N(fC(tl(w)))
    u = fB(tl(w))
    if u is H: return H
    return N(fA(u) if hd(u)==0 else fD(u))
F={'A':fA,'B':fB,'C':fC,'D':fD}
if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 12
    bad=cnt=0
    for L in range(n+1):
        for w in itertools.product((0,1),repeat=L):
            for q in 'ABCD':
                r=tm_exc(q,w); rr=F[q](w)
                cnt+=1
                if r[0]=='halt':
                    if rr is not H: bad+=1; print('M',q,w,r,rr)
                elif r[0]=='fuel': print('fuel',q,w)
                else:
                    exp = 'B' if hd(r[1])==1 else 'C'
                    if r[0]!=exp or strip(r[1])!=rr:
                        bad+=1
                        if bad<10: print('MISMATCH',q,w,r,rr)
    print('checked',cnt,'bad',bad)
