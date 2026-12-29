import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw
from collections import Counter
def gen(n):
    # structured random: runs of 0s/1s with geometric lengths
    out = []
    while len(out) < n:
        b = random.randint(0, 1); k = 1
        while random.random() < 0.6: k += 1
        out += [b] * k
    return out[:n]
if __name__ == "__main__":
    random.seed(int(sys.argv[1])); worst = {}
    for t in range(int(sys.argv[2])):
        n = random.randint(2, int(sys.argv[3]))
        g = gen if random.random() < 0.5 else (lambda n: [random.randint(0, 1) for _ in range(n)])
        L = g(random.randint(1, n)); R = g(random.randint(0, n))
        st = None
        while True:
            G, nb = split(L)
            if G is None: break
            a, ha = absw(L, R)
            if st is None or st[0] != nb:
                st = (nb, len(a), ha, a.count(0), a)
            N0 = st[1]
            gr = len(a) - N0
            key = N0
            if gr > worst.get(key, (-1,))[0]: worst[key] = (gr, ''.join(map(str, st[4][:st[2]])) + '[0]' + ''.join(map(str, st[4][st[2]+1:])))
            m = cycle23(L, R)
            if m[0] != 'A': break
            L, R = m[1], m[2]
    for k in sorted(worst): print(k, worst[k])
