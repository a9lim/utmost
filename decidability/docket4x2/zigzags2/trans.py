import sys, random
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'zigzags'))
from cyc import cycle23
from lp2 import split
from absw import absw
from growth import gen
from collections import Counter
random.seed(int(sys.argv[1])); C=Counter(); ex={}
def key(w,h,E0):
    d=h-E0; fl=len(w)-E0
    if d<-4: d='<-4'
    fl = '<0' if fl<0 else ('>3' if fl>3 else fl)
    return (d, fl)
for t in range(int(sys.argv[2])):
    n = random.randint(3, int(sys.argv[3]))
    g = gen if random.random() < 0.5 else (lambda k: [random.randint(0, 1) for _ in range(k)])
    L = g(random.randint(1, n)) + [1, 1]; R = g(random.randint(0, n))
    nb0=None; prev=None
    while True:
        G, nb = split(L)
        if G is None: break
        if nb0 is None: nb0=nb
        if nb!=nb0: break
        w,h=absw(L,R)
        if prev is None: E0=len(w)
        k=key(w,h,E0)
        if prev is not None: C[(prev,k)]+=1
        prev=k
        m = cycle23(L, R)
        if m[0] != 'A': C[(prev,m[0])]+=1; break
        L, R = m[1], m[2]
for s,c in sorted(C.items(), key=str): print(c, s)
