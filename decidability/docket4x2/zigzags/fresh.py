import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw, firstdiff
from growth import gen
from collections import Counter
random.seed(int(sys.argv[1])); K = int(sys.argv[4]); cnt = Counter()
for t in range(int(sys.argv[2])):
    n = random.randint(3, int(sys.argv[3]))
    g = gen if random.random() < 0.5 else (lambda k: [random.randint(0, 1) for _ in range(k)])
    L = g(random.randint(1, n)) + [1, 1]; R = g(random.randint(0, n))
    N0 = None
    while True:
        G, nb = split(L)
        if G is None: break
        a, ha = absw(L, R)
        if N0 is None: N0 = len(a)
        M = N0 - K
        s = ''.join(map(str, a[M:])) if M >= 0 else None
        if s is not None:
            if ha >= M:
                i = ha - M; s = s[:i] + '[' + s[i] + ']' + s[i+1:]
            else:
                s = '<' + s
            cnt[s] += 1
        m = cycle23(L, R)
        if m[0] != 'A': break
        G2, nb2 = split(m[1])
        if G2 is None or nb2 != nb: break
        L, R = m[1], m[2]
items = sorted(cnt.items(), key=lambda x: -x[1])
print(len(items))
for k, v in items[:60]: print(v, k)
