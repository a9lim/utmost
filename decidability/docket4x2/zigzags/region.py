import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from gaps import gaps
from lp2 import split
from collections import Counter
def region(L, R):
    G, nb = split(L)
    gr = gaps(R)
    ones = len(G) + len(gr)
    length = sum(G) + len(G) + 1 + sum(gr) + len(gr)   # cells from after barrier through last 1 (head cell counted)
    return ones, length, nb
cnt = Counter(); worst = Counter()
random.seed(7)
for t in range(20000):
    n = 14
    L = [random.randint(0, 1) for _ in range(random.randint(1, n))]
    R = [random.randint(0, 1) for _ in range(random.randint(0, n))]
    start = None
    while True:
        G, nb = split(L)
        if G is None: break
        o, ln, _ = region(L, R)
        if start is None or start[2] != nb: start = (o, ln, nb)
        worst['ones+'] = max(worst['ones+'], o - start[0])
        worst['len+'] = max(worst['len+'], ln - start[1])
        m = cycle23(L, R)
        if m[0] != 'A': break
        G2, nb2 = split(m[1])
        if G2 is not None:
            cnt['nb %+d' % (nb2 - nb)] += 1
        L, R = m[1], m[2]
print(cnt, worst)
