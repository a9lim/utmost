import sys
sys.path.insert(0, '.')
from probe import words
def run(w, st):
    f = {i + 1: c for i, c in enumerate(w)}; g = lambda i: f.get(i, 0)
    if st == 'B': y = 1
    elif st == 'A':
        if g(1) == 0: return 'halt', 1
        f[1] = 0; y = 2
    else:
        if g(1) == 0: f[1] = 1; y = 2
        else:
            f[1] = 0
            if g(2) == 0: return 'halt', 2
            f[2] = 0; y = 3
    far = y
    for _ in range(10**6):
        if y <= 0: return 'exit', far
        far = max(far, y + 1)
        if g(y) == 0: f[y] = 1; y -= 2
        elif g(y + 1) == 0: f[y], f[y + 1] = 0, 1; y += 2
        elif g(y + 2) == 1: f[y] = f[y + 1] = f[y + 2] = 0; y += 3
        else: return 'halt', max(far, y + 2)
    return 'long', far
N = int(sys.argv[1]); best = {}
for w in words(N):
    for st in 'ABD':
        k, far = run(w, st)
        L = len(w)
        if far - L > best.get(L, (-99,))[0]: best[L] = (far - L, st, ''.join(map(str, w)), k)
for L in sorted(best): print(L, *best[L])
