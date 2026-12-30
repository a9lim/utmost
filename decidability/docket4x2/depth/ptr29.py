# #29 reflected as the B-pointer system. tape dict, cells 1..; start state X at cell 1.
import sys, itertools, collections, random
def start(w, X):
    f = {i + 1: c for i, c in enumerate(w)}; g = lambda i: f.get(i, 0)
    if X == 'B': return f, 1
    if X == 'A':
        if g(1) == 0: return f, None
        f[1] = 0; return f, 2
    # D
    if g(1) == 0: f[1] = 1; return f, 2
    f[1] = 0
    if g(2) == 0: return f, None
    f[2] = 0; return f, 3
def run(w, X, log=False, N=10**6):
    f, y = start(w, X); L = len(w)
    if y is None: return 'halt', 0, []
    g = lambda i: f.get(i, 0)
    far = y + 1  # head positions reached: y.. (D at y+1 etc.)
    ev = []
    for n in range(N):
        if y <= 0: return 'exit', far - L, ev
        if g(y) == 0: f[y] = 1; y -= 2
        elif g(y + 1) == 0: f[y], f[y + 1] = 0, 1; far = max(far, y + 2); y += 2
        elif g(y + 2) == 1:
            if log: ev.append(('sw', y - L))
            f[y] = f[y + 1] = f[y + 2] = 0; far = max(far, y + 3); y += 3
        else:
            far = max(far, y + 2); return 'halt', far - L, ev
        far = max(far, y)
    return 'long', far - L, ev
if __name__ == '__main__':
    n = int(sys.argv[1])
    best = collections.Counter()
    for L in range(1, n + 1):
        m = 0
        for w in itertools.product((0, 1), repeat=L):
            if w[-1] == 0: continue
            for X in 'ABD':
                k, d, ev = run(w, X)
                m = max(m, d)
        print(L, m, flush=True)
