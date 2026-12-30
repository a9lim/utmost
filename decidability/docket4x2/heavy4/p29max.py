import sys, itertools
sys.path.insert(0, '.')
from probe import words
def run(w, st):
    f = {i + 1: c for i, c in enumerate(w)}; g = lambda i: f.get(i, 0)
    if st == 'B': y = 1
    elif st == 'A':
        if g(1) == 0: return 'halt', [], f
        f[1] = 0; y = 2
    else:
        if g(1) == 0: f[1] = 1; y = 2
        else:
            f[1] = 0
            if g(2) == 0: return 'halt', [], f
            f[2] = 0; y = 3
    ev = []
    for _ in range(100000):
        if y <= 0: return 'exit', ev, f
        if g(y) == 0: f[y] = 1; y -= 2; ev.append('a')
        elif g(y + 1) == 0: f[y], f[y + 1] = 0, 1; y += 2; ev.append('b')
        elif g(y + 2) == 1: f[y] = f[y + 1] = f[y + 2] = 0; y += 3; ev.append('c')
        else: return 'halt', ev, f
    return 'long', ev, f
def comp(ev):
    return ' '.join(k + str(len(list(g))) for k, g in itertools.groupby(''.join(ev)))
N = int(sys.argv[1])
best = {}
for w in words(N):
    for st in 'ABD':
        k, ev, f = run(w, st)
        L = len(w)
        if L not in best or len(ev) > best[L][0]:
            best[L] = (len(ev), st, ''.join(map(str, w)), k, comp(ev))
for L in sorted(best): print(L, *best[L])
