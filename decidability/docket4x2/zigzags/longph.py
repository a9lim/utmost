import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from gaps import gaps
from lp2 import split
def wstr(L, R):
    # tape from barrier rightward, head marked
    G, nb = split(L)
    s = ''
    for g in reversed(G): s += '0' * g + '1'
    s = s[:-1]  # last char is the 1 ... wait: G from head; reversed far first
    return None
def tape(L, R):
    G, nb = split(L)
    gl = gaps(L)
    # number of L cells up to and including the barrier's second 1
    cut = sum(G) + len(G) + 1
    Lpart = L[:cut]
    return ''.join(map(str, reversed(Lpart))) + '[0]' + ''.join(map(str, R))
best = []
random.seed(int(sys.argv[1]))
for t in range(int(sys.argv[2])):
    n = int(sys.argv[3])
    L = [random.randint(0, 1) for _ in range(random.randint(1, n))]
    R = [random.randint(0, 1) for _ in range(random.randint(0, n))]
    hist = []
    while True:
        G, nb = split(L)
        if G is None: break
        if hist and hist[-1][0] != nb: hist = []
        hist.append((nb, tape(L, R)))
        m = cycle23(L, R)
        if m[0] != 'A': break
        if len(hist) > (len(best) if best else 0): best = list(hist)
        L, R = m[1], m[2]
for nb, s in best: print(s)
