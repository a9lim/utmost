import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw, firstdiff
from growth import gen
def parse_tokens(T):
    i = 0; n00 = 0; n010 = 0
    while i < len(T):
        if T[i:i+2] == [0, 0]: n00 += 1; i += 2
        elif T[i:i+3] == [0, 1, 0]: n010 += 1; i += 3
        else: return None
    return n00, n010
def records(N, n, seed):
    """yield consecutive pairs of decomposed A-visits: (w, h, p) where p is the previous cycle's turn cell"""
    random.seed(seed)
    for t in range(N):
        nn = random.randint(3, n)
        g = gen if random.random() < 0.5 else (lambda k: [random.randint(0, 1) for _ in range(k)])
        L = g(random.randint(1, nn)) + [1, 1]; R = g(random.randint(0, nn))
        seq = []
        while True:
            G, nb = split(L)
            if G is None: break
            m = cycle23(L, R)
            if m[0] != 'A': break
            G2, nb2 = split(m[1])
            if G2 is None or nb2 != nb: break
            a, ha = absw(L, R); b, hb = absw(m[1], m[2])
            p = firstdiff(a, b)[0]
            seq.append((b, hb, p, ' '.join(m[-1])))
            L, R = m[1], m[2]
        for x, y in zip(seq, seq[1:]):
            yield x, y
if __name__ == '__main__':
    from collections import Counter
    c = Counter()
    for (w, h, p, tk), _ in records(3000, 16, 1):
        T = w[p + 2:h]
        ok = w[p - 1:p + 2] == [0, 1, 0] if p >= 1 else w[p:p+2] == [1, 0]
        c[(ok, parse_tokens(T) is not None)] += 1
    print(c)
