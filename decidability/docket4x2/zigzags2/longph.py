import sys, random
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'zigzags'))
from cyc import cycle23
from lp2 import split
from absw import absw
from growth import gen
def fmt(w, h, E0):
    s=''
    for i in range(max(len(w),E0+1)):
        if i==E0: s+='|'
        x = w[i] if i < len(w) else 0
        s += '[%d]'%x if i==h else str(x)
    return s
random.seed(int(sys.argv[1])); best=[]
for t in range(int(sys.argv[2])):
    n = random.randint(3, int(sys.argv[3]))
    g = gen if random.random() < 0.5 else (lambda k: [random.randint(0, 1) for _ in range(k)])
    L = g(random.randint(1, n)) + [1, 1]; R = g(random.randint(0, n))
    ph=[]; nb0=None
    while True:
        G, nb = split(L)
        if G is None: ph.append('Q'); break
        if nb0 is None: nb0=nb
        if nb!=nb0:
            best.append((len(ph),ph)); ph=[]; nb0=nb
        w,h=absw(L,R); ph.append((w,h))
        m = cycle23(L, R)
        if m[0] != 'A': ph.append(m[0]); break
        L, R = m[1], m[2]
    best.append((len(ph),ph))
best.sort(key=lambda x:-x[0])
for k,ph in best[:int(sys.argv[4])]:
    E0=len(ph[0][0])
    print('---',k)
    for c in ph:
        if isinstance(c,str): print(c); continue
        print(fmt(c[0],c[1],E0))
