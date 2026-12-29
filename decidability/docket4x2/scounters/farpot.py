"""Far-end potential for a recursion D (4x2-scounters.md section 5).

mu(w) = |w| + P(sfx_k(w)) with sfx_k the far k cells (the whole word if shorter). If every
recursion case of D puts cells only in front of a sub-call's output (or rewrites a prefix of
at most j cells), then mu(D w) <= mu(w) propagates by induction on mu for words longer than
k + j, and termination follows (every call edge drops mu by at least 1). The base: for every
word w of at most k + j cells, P(sfx_k(w)) >= P(sfx_k(D w)) + |D w| - |w|. P exists iff the
graph sfx_k(w) -> sfx_k(D w) weighted by growth has no positive cycle (Bellman-Ford).
usage: farpot.py M K J [no00]    M in {M5}
"""
import sys, itertools
sys.setrecursionlimit(100000)
M, K, J = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
lang = sys.argv[4] if len(sys.argv) > 4 else 'all'
if M == 'M5':
    from m5chain import D
def sfx(u): return tuple(u[-K:]) if len(u) > K else tuple(u)
nodes = set(); edges = []
for n in range(K + J + 1):
    for bits in itertools.product((0, 1), repeat=max(0, n - 1)):
        w = bits + (1,) if n else ()
        if lang == 'no00' and '00' in ''.join(map(str, w)): continue
        r, u = D(w)
        nodes.add(sfx(w))
        if r == 'H': continue
        nodes.add(sfx(u)); edges.append((sfx(w), sfx(u), len(u) - len(w), w))
P = dict.fromkeys(nodes, 0); ch = True
for it in range(len(nodes) + 2):
    ch = False
    for a, b, g, w in edges:
        if P[b] + g > P[a]:
            P[a] = P[b] + g; ch = True
    if not ch: break
    if max(P.values()) > 10 * (K + J): break
print('K', K, 'J', J, lang, 'feasible' if not ch else 'POSITIVE CYCLE', 'maxP', max(P.values()), 'nodes', len(nodes), 'edges', len(edges), 'maxg', max(g for _, _, g, _ in edges))
if not ch and len(sys.argv) > 5:
    for s in sorted(P, key=lambda s: (len(s), s)):
        if P[s]: print('  ', ''.join(map(str, s)), P[s])
# a positive cycle, by longest-path relaxation with predecessors
if ch:
    import collections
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
    print('cycle (far end before -> after, growth, word), far cells near-first:')
    for a, b, g, w in cyc: print('  ', ''.join(map(str, a)), '->', ''.join(map(str, b)), 'g', g, ' w', ''.join(map(str, w)))
