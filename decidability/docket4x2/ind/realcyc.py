"""the real key graph: keys (state, full key at precision K: the word if its extent is at most K,
else its first K cells and the class of the rest); an edge from a visit's key to each sub-visit's key,
weighted 1 - g with g the most the word below grew before it (real, over all tails up to N). Edges into
exact keys of extent <= sim are dropped (simulated). Is there a cycle of total weight <= 0 (no
ext*B + pot measure, whatever the table)? With W, the weight-first version is not tried."""
import sys, collections
from vis3 import *
from surv import D as DF
def cls(dfa, w):
    l = 0
    for x in reversed(w): l = dfa[l][x]
    return l
def key(dfa, K, q, L):
    if len(L) <= K: return (q, L, 0)
    return (q, L[:K], cls(dfa, L[K:]))
def ks(k):
    q, p, l = k
    return '%s:%s%s' % (S[q], ''.join(map(str, p)), ('|%d' % l) if l else '$')
def graph(spec, side, N, K, sim):
    dfa, R = DF[(spec, side)]; R = set(R); M = mach(spec, side)
    E = {}
    for n in range(1, N + 1):
        for L in wordsR(n, dfa, R):
            for q in M[2]:
                r, w, sv = visit3(M, q, L)
                kp = key(dfa, K, q, L)
                for s in sv:
                    q2, u = s[0], s[1]
                    if len(u) <= sim: continue
                    g = len(u) - (n - 1)
                    kc = key(dfa, K, q2, u)
                    e = (kp, kc)
                    if e not in E or E[e][0] < g: E[e] = (g, L, q)
    return E
def badcycle(E):
    nodes = sorted({k for e in E for k in e}, key=str); idx = {k: i for i, k in enumerate(nodes)}
    BIG = len(nodes) + 1
    adj = collections.defaultdict(list)
    for (a, b), (g, L, q) in E.items(): adj[idx[a]].append((idx[b], (1 - g) * BIG - 1))
    # Bellman-Ford from a virtual source
    V = len(nodes); dist = [0] * V; pred = [None] * V
    x = None
    for it in range(V + 1):
        x = None
        for a in range(V):
            for b, w in adj[a]:
                if dist[a] + w < dist[b]: dist[b] = dist[a] + w; pred[b] = a; x = b
        if x is None: return None, len(nodes)
    for _ in range(V): x = pred[x]
    cyc = [x]; y = pred[x]
    while y != x: cyc.append(y); y = pred[y]
    cyc.reverse()
    out = []
    for i in range(len(cyc)):
        a, b = nodes[cyc[i]], nodes[cyc[(i + 1) % len(cyc)]]
        g, L, q = E[(a, b)]
        out.append('%s -g%d-> ' % (ks(a), g))
    return ''.join(out), len(nodes)
if __name__ == '__main__':
    spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
    for K in map(int, sys.argv[4].split(',')):
        E = graph(spec, side, N, K, K)
        c, nn = badcycle(E)
        print(spec, side, 'N', N, 'K', K, 'keys', nn, 'edges', len(E), 'OK' if c is None else 'BAD ' + c, flush=True)
