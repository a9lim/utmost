import sys, random, re
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'zigzags'))
from cyc import cycle23
from lp2 import split
from absw import absw
from growth import gen
from collections import Counter
random.seed(int(sys.argv[1])); C=Counter(); ex={}
for t in range(int(sys.argv[2])):
    n = random.randint(3, int(sys.argv[3]))
    g = gen if random.random() < 0.5 else (lambda k: [random.randint(0, 1) for _ in range(k)])
    L = g(random.randint(1, n)) + [1, 1]; R = g(random.randint(0, n))
    nb0=None; first=True; broke=False
    while True:
        G, nb = split(L)
        if G is None: break
        if nb0 is None: nb0=nb
        if nb!=nb0: break
        w,h=absw(L,R)
        if first: E0=len(w); first=False
        fl=len(w)-E0
        if fl>=1 and h<=E0-3: broke=True
        m = cycle23(L, R)
        if m[0] != 'A': break
        G2,nb2=split(m[1])
        if broke and G2 is not None and nb2==nb:
            w2,h2=absw(m[1],m[2])
            d=h2-h
            C[d]+=1
            if d not in ex: ex[d]=(''.join(map(str,w[max(0,h-12):h]))+'[0]'+''.join(map(str,w[h+1:h+14])), ' '.join(m[-1]))
        L, R = m[1], m[2]
for d in sorted(C): print(d, C[d], ex[d])
