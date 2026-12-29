"""Far-end potential for M4's recursion A (4x2-m4.md).
mu(w) = |w| + P(sfx_K(w)), sfx_K the far K cells (the whole word if shorter). Every case of A
puts cells only in front of a sub-call's output or rewrites a 2-cell prefix, so mu(A w) <= mu(w)
propagates from the words of at most K + 1 cells (base), and every call edge drops mu.
P exists iff the graph sfx(w) -> sfx(A w), weighted by growth, has no positive cycle.
Calls that escape (E) or glide (G, the exact repeat A(11001)) have no edge.
usage: farpot4.py K [J=1] [no000] [print]"""
import sys, itertools, functools, collections
sys.setrecursionlimit(1000000)
K = int(sys.argv[1]); J = int(sys.argv[2]) if len(sys.argv) > 2 else 1
lang = sys.argv[3] if len(sys.argv) > 3 else 'all'
PSI = {'B': ('C', '1'), 'C': ('B', '1'), 'D': ('B', '0')}
def strip(w): return w.rstrip('0')
def psi(res):
    if isinstance(res, str): return res
    r, u = res; s, c = PSI[r]; return (s, strip(c + u))
STACK = set()
@functools.lru_cache(maxsize=None)
def A(w):
    if w in STACK: return 'G'
    STACK.add(w)
    try: return A1(w)
    finally: STACK.discard(w)
def A1(w):
    if w == '': return 'E'
    if w[0] == '0': return psi(A(strip(w[1:])))
    if len(w) == 1 or w[1] == '0': return ('D', strip('01' + w[2:]))
    res = A(strip(w[2:]))
    if isinstance(res, str): return res
    r, u = res
    if r == 'B': return ('D', strip('01' + u))
    if r == 'C': return psi(A(strip('1' + u)))
    return psi(psi(A(u)))
def sfx(u): return u[-K:] if len(u) > K else u
nodes = set(); edges = []
for n in range(K + J + 1):
    for bits in itertools.product('01', repeat=max(0, n - 1)):
        w = ''.join(bits) + '1' if n else ''
        if lang == 'no000' and '000' in w: continue
        res = A(w)
        nodes.add(sfx(w))
        if isinstance(res, str): continue
        r, u = res
        nodes.add(sfx(u)); edges.append((sfx(w), sfx(u), len(u) - len(w), w))
P = dict.fromkeys(nodes, 0)
for it in range(len(nodes) + 2):
    ch = False
    for a, b, g, w in edges:
        if P[b] + g > P[a]:
            P[a] = P[b] + g; ch = True
    if not ch: break
print('K', K, 'J', J, lang, 'feasible' if not ch else 'POSITIVE CYCLE', 'maxP', max(P.values()), 'nodes', len(nodes), 'edges', len(edges), 'maxg', max(g for _, _, g, _ in edges))
if not ch and 'print' in sys.argv:
    for s in sorted(P, key=lambda s: (len(s), s)):
        if P[s]: print('  ', s, P[s])
if ch:
    P = dict.fromkeys(nodes, 0); pred = {}
    for it in range(len(nodes) + 1):
        last = None
        for a, b, g, w in edges:
            if P[b] + g > P[a]:
                P[a] = P[b] + g; pred[a] = (b, g, w); last = a
    x = last
    for _ in range(len(nodes)): x = pred[x][0]
    cyc = []; y = x
    while True:
        b, g, w = pred[y]; cyc.append((y, b, g, w)); y = b
        if y == x: break
    print('cycle (far end before -> after, growth, word), near-first:')
    for a, b, g, w in cyc: print('  ', a, '->', b, 'g', g, ' w', w)
