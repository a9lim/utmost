import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from gaps import gaps
from lp2 import split
def absw(L, R):
    """absolute string from just right of barrier (2nd 1 of 11) to last 1; head index"""
    G, nb = split(L)
    cut = sum(G) + len(G)   # cells of L strictly between head and barrier's near 1 ... incl. the near 1?
    Lp = L[:cut]            # includes 1s ending each gap in G; the last one is the barrier's near 1
    Lp = Lp[:-1]            # drop barrier near 1
    Rp = list(R)
    while Rp and Rp[-1] == 0: Rp.pop()
    s = list(reversed(Lp)) + [0] + Rp
    return s, len(Lp)
def firstdiff(a, b):
    n = max(len(a), len(b))
    for i in range(n):
        x = a[i] if i < len(a) else 0; y = b[i] if i < len(b) else 0
        if x != y: return i, x, y
    return None
if __name__ == '__main__':
    from collections import Counter
    cnt = Counter()
    random.seed(3)
    for t in range(20000):
        n = 14
        L = [random.randint(0, 1) for _ in range(random.randint(1, n))]
        R = [random.randint(0, 1) for _ in range(random.randint(0, n))]
        while True:
            G, nb = split(L)
            if G is None: break
            m = cycle23(L, R)
            if m[0] != 'A': break
            G2, nb2 = split(m[1])
            if G2 is not None and nb2 == nb:
                a, ha = absw(L, R); b, hb = absw(m[1], m[2])
                fd = firstdiff(a, b)
                if fd is None: cnt['same'] += 1
                else: cnt['inc' if (fd[1], fd[2]) == (0, 1) else 'dec'] += 1
            L, R = m[1], m[2]
    print(cnt)
