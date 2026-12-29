import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw
from lp6 import cnt_sub
def phase(L, R):
    out = []
    G, nb = split(L)
    while True:
        G, nb2 = split(L)
        if G is None or nb2 != nb: break
        out.append((L, R))
        m = cycle23(L, R)
        if m[0] != 'A': break
        L, R = m[1], m[2]
    return out
def fmt(w, h): return ''.join(map(str, w[:h])) + '[0]' + ''.join(map(str, w[h+1:]))
if __name__ == '__main__':
    random.seed(int(sys.argv[1])); rows = []
    for t in range(int(sys.argv[2])):
        n = int(sys.argv[3])
        L = [random.randint(0, 1) for _ in range(random.randint(1, n))] + [1, 1]
        R = [random.randint(0, 1) for _ in range(random.randint(0, n))]
        ph = phase(L, R)
        Ns = [len(absw(*c)[0]) for c in ph]
        for i, c in enumerate(ph):
            w, h = absw(*c)
            M = max(Ns[i:]) - Ns[i]
            rows.append((M, fmt(w, h)))
    rows.sort(key=lambda r: -r[0])
    seen = set()
    for M, s in rows:
        if M < 3: break
        if s in seen: continue
        seen.add(s); print(M, s)
        if len(seen) > 40: break
