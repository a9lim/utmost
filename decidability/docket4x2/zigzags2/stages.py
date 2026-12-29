"""Check the stage structure of T23 phases: pre-growth (right end non-increasing, no t0 at end),
then clean (R == 01), then glider (G1: L=001.., R=010..; G2: L=0101.., R=01..)."""
import sys, random
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'zigzags'))
from cyc import cycle23
from lp2 import split
from absw import absw
from growth import gen
from collections import Counter
def strip(l):
    l=list(l)
    while l and l[-1]==0: l.pop()
    return l
def pre(l,p): return [l[i] if i<len(l) else 0 for i in range(len(p))]==list(p)
random.seed(int(sys.argv[1])); C=Counter(); viol=Counter(); ex={}
for t in range(int(sys.argv[2])):
    n = random.randint(3, int(sys.argv[3]))
    g = gen if random.random() < 0.5 else (lambda k: [random.randint(0, 1) for _ in range(k)])
    L = g(random.randint(1, n)) + [1, 1]; R = g(random.randint(0, n))
    nb0=None; stage='pre'; first=True; Nprev=None
    while True:
        G, nb = split(L)
        if G is None: break
        if nb0 is None: nb0=nb
        if nb!=nb0:
            nb0=nb; stage='pre'; first=True
        w,h=absw(L,R)
        N=len(w)
        if first: E0=N; first=False; Nprev=N
        # classify current A visit
        Rs=strip(R)
        isclean = (Rs==[0,1])
        g1 = pre(L,[0,0,1]) and pre(R,[0,1,0])
        g2 = pre(L,[0,1,0,1]) and pre(R,[0,1])
        if stage=='pre':
            if N>Nprev: viol['pre-grow']+=1
        elif stage=='clean':
            if not isclean: viol['clean-notR01']+=1; ex.setdefault('c',(L[:12],R[:12]))
        elif stage=='glider':
            if not (g1 or g2): viol['glider-notG']+=1; ex.setdefault('g',(L[:12],R[:12]))
        m = cycle23(L, R)
        if m[0] != 'A': C[(stage,m[0])]+=1; break
        L2,R2=m[1],m[2]
        G2_, nb2 = split(L2)
        if G2_ is None or nb2!=nb:
            C[(stage,'phase-end')]+=1
            L,R=L2,R2; continue
        w2,h2=absw(L2,R2)
        grew = len(w2)>N
        C[(stage,'grew' if grew else 'nogrow')]+=1
        if stage=='pre' and grew: stage='clean'
        elif stage=='clean' and not grew: stage='glider'
        elif stage=='glider' and grew: viol['glider-grow']+=1
        if stage=='pre' and len(w2)>Nprev: viol['pre-N']+=1
        Nprev=len(w2)
        L,R=L2,R2
print(sorted(C.items())); print(viol); print(ex)
