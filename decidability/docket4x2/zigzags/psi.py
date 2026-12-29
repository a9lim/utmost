import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw, firstdiff
from collections import Counter
def run(pot, seed=3, N=20000, n=14, show=8):
    random.seed(seed); cnt = Counter(); ex = {}
    for t in range(N):
        L = [random.randint(0, 1) for _ in range(random.randint(1, n))]
        R = [random.randint(0, 1) for _ in range(random.randint(0, n))]
        while True:
            G, nb = split(L)
            if G is None: break
            m = cycle23(L, R)
            if m[0] != 'A': break
            G2, nb2 = split(m[1])
            if G2 is None or nb2 != nb: break
            a, ha = absw(L, R); b, hb = absw(m[1], m[2])
            d = pot(b, hb) - pot(a, ha)
            cnt['d%+d' % d] += 1
            if d > 0:
                k = ' '.join(m[-1]); s1 = ''.join(map(str, a[:ha])) + '[0]' + ''.join(map(str, a[ha+1:]))
                s2 = ''.join(map(str, b[:hb])) + '[0]' + ''.join(map(str, b[hb+1:]))
                if k not in ex or len(ex[k]) > len(s1 + s2): ex[k] = s1 + '  ->  ' + s2
                cnt[k] += 1
            L, R = m[1], m[2]
    for k, v in cnt.most_common(show): print('  ', v, k, ex.get(k, ''))
def s0(w):
    i = 0
    while i < len(w) and w[i] == 0: i += 1
    return i
if __name__ == '__main__':
    print('N + s0'); run(lambda w, h: len(w) + s0(w))
