"""Realized far-end transitions: over real visits on every word to N cells, each maximal call whose
argument has at most K cells (its parent's has more) changes the far K cells of the tape (padded on the
near side by the cells before it) from W to W' with growth g. Graph of W -> W' with weight g; Bellman-Ford
for a positive cycle. usage: realized.py K N"""
import sys, itertools, collections
sys.setrecursionlimit(100000)
K, N = int(sys.argv[1]), int(sys.argv[2])
PSI = {'B': ('C', 1), 'C': ('B', 1), 'D': ('B', 0)}
EDGES = collections.Counter()
EX = {}
def run(v):
    t = [int(c) for c in v] + [0] * 64
    far = [len(v) - 1]
    def window():
        f = max(i for i in range(len(t)) if t[i])
        return ''.join(map(str, t[f - K + 1:f + 1])) if f - K + 1 >= 0 else ''.join(map(str, t[:f + 1])).rjust(K, '.'), f
    def A(o, depth):
        # call A at offset o on the tape t; returns state or 'E'/'G'; mutates t
        if depth > 400: raise RuntimeError('G')
        f = max(i for i in range(len(t)) if t[i]) if any(t) else -1
        if o >= len(t) - 4: t.extend([0] * 64)
        isfar = (f - o + 1) <= K
        if isfar and not A.infar:
            A.infar = True
            w0, f0 = window()
            try:
                r = A1(o, depth)
            finally:
                A.infar = False
            w1, f1 = window()
            EDGES[(w0, w1, f1 - f0)] += 1
            EX.setdefault((w0, w1, f1 - f0), v)
            return r
        return A1(o, depth)
    A.infar = False
    def A1(o, depth):
        f = max(i for i in range(len(t)) if t[i]) if any(t) else -1
        if o > f: raise RuntimeError('E')
        if t[o] == 0:
            return psi(o, A(o + 1, depth + 1))
        if t[o + 1] == 0:
            t[o], t[o + 1] = 0, 1; return 'D'
        t[o + 1] = 0
        r = A(o + 2, depth + 1)
        if r == 'B':
            t[o + 1] = 1; t[o] = 0; return 'D'
        if r == 'C':
            t[o + 1] = 1; t[o] = 0
            return psi(o, A(o + 1, depth + 1))
        t[o + 1] = 0; t[o] = 0
        return psi(o, psi(o + 1, A(o + 2, depth + 1)))
    def psi(o, r):
        s, c = PSI[r]; t[o] = c; return s
    try:
        A(0, 0); return True
    except RuntimeError:
        return False
for n in range(1, N + 1):
    for b in itertools.product('01', repeat=n - 1):
        run(''.join(b) + '1')
nodes = set()
for (a, b, g) in EDGES: nodes.add(a); nodes.add(b)
P = dict.fromkeys(nodes, 0)
for it in range(len(nodes) + 2):
    ch = False
    for (a, b, g) in EDGES:
        if P[b] + g > P[a]: P[a] = P[b] + g; ch = True
    if not ch: break
print('K', K, 'N', N, 'nodes', len(nodes), 'edges', len(EDGES), 'feasible' if not ch else 'POSITIVE CYCLE', 'maxP', max(P.values()))
if len(sys.argv) > 3:
    # print a positive cycle
    P = dict.fromkeys(nodes, 0); pred = {}
    for it in range(len(nodes) + 1):
        last = None
        for (a, b, g) in EDGES:
            if P[b] + g > P[a]: P[a] = P[b] + g; pred[a] = (b, g); last = a
    x = last
    for _ in range(len(nodes)): x = pred[x][0]
    y = x
    while True:
        b, g = pred[y]; print('  ', y, '->', b, 'g', g, EX[(y, b, g)], EDGES[(y, b, g)]); y = b
        if y == x: break
