import sys, random, itertools
def run(f, y):
    g = lambda i: f.get(i, 0); sw = []
    for _ in range(10**6):
        if y <= 0: return 'exit', sw
        if g(y) == 0: f[y] = 1; y -= 2
        elif g(y + 1) == 0: f[y], f[y + 1] = 0, 1; y += 2
        elif g(y + 2) == 1:
            hi = max([k for k, v in f.items() if v] + [y + 3])
            sw.append((y, tuple(g(x) for x in range(1, hi + 2))))
            f[y] = f[y + 1] = f[y + 2] = 0; y += 3
        else: return 'halt', sw
    return 'long', sw
def keys(y, t):
    # candidate orders: plain lex; lex with cells swapped in pairs of the pointer's parity
    L = list(t) + [0] * 4
    plain = tuple(L)
    pi = y % 2                    # T cells have parity of y
    sw = []
    for x in range(1, len(L) + 1):
        pass
    # digits from the wall in the pairing of parity pi
    s0 = 1 if pi == 1 else 0
    dig = []
    for x in range(s0, len(L) + 1, 2):
        T = L[x - 1] if x >= 1 else 0; O = L[x] if x < len(L) else 0
        dig.append(T + 2 * O)
    return {'plain': plain, 'digits': tuple(dig), 'revplain': tuple(1 - v for v in plain)}
random.seed(2)
viol = {}
for trial in range(3000):
    L = random.randint(3, 30)
    w = [random.randint(0, 1) for _ in range(L)]
    f = {i + 1: c for i, c in enumerate(w)}
    k, sw = run(f, random.randint(1, L))
    for (y1, t1), (y2, t2) in zip(sw, sw[1:]):
        k1, k2 = keys(y1, t1), keys(y2, t2)
        for name in k1:
            a, b = k1[name], k2[name]
            n = max(len(a), len(b)); a = a + (0,) * (n - len(a)); b = b + (0,) * (n - len(b))
            viol.setdefault(name, [0, 0])
            viol[name][0 if a < b else 1] += 1
print(viol)
