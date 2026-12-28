#!/usr/bin/env python3
"""The walk's A check with a ranking: the number of 1s below the known prefix (prototype).

Notes: ../targets/4x2-walk-precision.md. V and W as in walkref.py (translated cyclers as
escapes; not rechecked here). A key (q, p) stands for the words p X, X anything: X is the
part *below* the key. Every outcome carries d, an upper bound on how much the visit changed
the number of 1s below: a cell read from X (heads on an empty prefix) counts -1 if it held
a 1 (it moves into the known prefix), and a cell cut off the bottom of a word longer than K
counts +1 if it holds a 1 (it moves back below). Sub-visits are relative to the same X, so
bounds add. A walk edge carries the largest d behind it. The check passes if every cycle
outside the glider has negative weight: a round of such a cycle takes at least one 1 out of
the part below, which holds finitely many. walkabs.py is the case that allows no cycle at
all. Bounds are clipped to [-D, D]; above D counts as unbounded.

python3 walkw.py [-K11] [-D3] [--mirror] SPEC...
"""
import sys, itertools
from walkabs import table, mirror
from walkref import tc_tail_set

def analyze(spec, K, D=3, out=print, tails=tc_tail_set, ret=False):
    T, m = table(spec)
    S_ = 'ABCDEFGH'
    INF = D + 1; LOW = -INF - 1
    def add(a, b):
        if a >= INF or b >= INF: return INF
        s = a + b
        return INF if s > D else max(s, -D)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
    R, base = tails(T, lent)
    if R is None: return 'V fails: ' + base
    WORDS = [p for n in range(K + 1) for p in itertools.product((0, 1), repeat=n)]
    S = {(q, p): {} for q in lent for p in WORDS}      # outcome -> largest bound
    for q in lent:
        for o in base[q]: S[(q, ())][o] = 0
    deps = {k: set() for k in S}
    def heads(p):
        return [(p[0], p[1:], 0)] if p else [(0, (), 0), (1, (), -1)]
    def proc(q, x, rest, d0, reader):
        res = {}; todo = [(q, x, rest, d0)]; best = {}
        while todo:
            q1, x1, r1, d1 = todo.pop()
            st = (q1, x1, r1)
            if best.get(st, LOW) >= d1: continue
            best[st] = d1
            a = T[(q1, x1)]
            if a is None:
                res[None] = 0; continue
            w, dr, q2 = a
            if dr == 'R':
                word = (w,) + r1; d2 = d1
                if len(word) > K:
                    d2 = add(d2, sum(word[K:])); word = word[:K]
                o = (q2, word)
                if res.get(o, LOW) < d2: res[o] = d2
                continue
            k2 = (q2, r1)
            if reader is not None: deps[k2].add(reader)
            for o, d in list(S[k2].items()):
                if o is None or o == 'E': res[o] = 0; continue
                todo.append((o[0], w, o[1], add(d1, d)))
        return res
    work = list(S); inwork = set(work)
    while work:
        key = work.pop(); inwork.discard(key)
        q, p = key; ch = False
        for x, rest, d0 in heads(p):
            for o, d in proc(q, x, rest, d0, key).items():
                if S[key].get(o, LOW) < d: S[key][o] = d; ch = True
        if ch:
            for k in deps[key]:
                if k not in inwork: work.append(k); inwork.add(k)
    starts = [(q, ()) for q in rent]
    succ = {}; todo = list(starts); seen = set(starts)
    while todo:
        u = todo.pop()
        succ[u] = proc(u[0], 0, u[1], 0, None)
        for v in succ[u]:
            if v is None or v == 'E' or v in seen: continue
            seen.add(v); todo.append(v)
    G = set(succ); changed = True
    while changed:
        changed = False
        for u in list(G):
            if any(v is None or v == 'E' or v not in G for v in succ[u]):
                G.discard(u); changed = True
    # every cycle outside G must have negative weight: no cycle with weight >= 0.
    # Scale: weight' = weight * N + 1 makes zero-weight cycles positive; find a positive
    # cycle by Bellman-Ford longest paths per strongly connected component.
    nodes = [u for u in succ if u not in G]
    idx = {u: i for i, u in enumerate(nodes)}
    E = []
    for u in nodes:
        for v, d in succ[u].items():
            if v is None or v == 'E' or v in G: continue
            E.append((idx[u], idx[v], d))
    N = len(nodes) + 1
    # strongly connected components (iterative Tarjan)
    adj = [[] for _ in nodes]
    for a, b, d in E: adj[a].append((b, d))
    index = [None] * len(nodes); low = [0] * len(nodes); onst = [False] * len(nodes)
    st = []; comp = [None] * len(nodes); nc = 0; counter = 0
    for s0 in range(len(nodes)):
        if index[s0] is not None: continue
        stack = [(s0, 0)]; index[s0] = low[s0] = counter; counter += 1; st.append(s0); onst[s0] = True
        while stack:
            v, i = stack[-1]
            if i < len(adj[v]):
                stack[-1] = (v, i + 1); w = adj[v][i][0]
                if index[w] is None:
                    index[w] = low[w] = counter; counter += 1; st.append(w); onst[w] = True
                    stack.append((w, 0))
                elif onst[w]: low[v] = min(low[v], index[w])
            else:
                stack.pop()
                if stack: low[stack[-1][0]] = min(low[stack[-1][0]], low[v])
                if low[v] == index[v]:
                    while True:
                        w = st.pop(); onst[w] = False; comp[w] = nc
                        if w == v: break
                    nc += 1
    bad = None; ncyc = 0; kind = ''
    def relaxes(members, inner, wt):
        dist = {v: 0 for v in members}
        for it in range(len(members) + 1):
            upd = False
            for a, b, d in inner:
                nd = dist[a] + wt(d)
                if nd > dist[b]: dist[b] = nd; upd = True
            if not upd: return False
        return True
    for c in range(nc):
        members = [v for v in range(len(nodes)) if comp[v] == c]
        inner = [(a, b, d) for a, b, d in E if comp[a] == c and comp[b] == c]
        if not inner: continue
        ncyc += 1
        if any(d >= INF for a, b, d in inner): bad = members; kind = 'unbounded edge'; break
        if relaxes(members, inner, lambda d: d * N + 1):
            bad = members
            kind = 'positive cycle' if relaxes(members, inner, lambda d: d) else 'zero cycle'
            break
    show = lambda u: S_[u[0]] + ':' + ''.join(map(str, u[1]))
    if bad is not None:
        out('  a cycle of weight >= 0 among: ' + ' '.join(show(nodes[v]) for v in bad[:8]))
        return 'fails at K=%d (%s)' % (K, kind)
    if ret:
        return dict(T=T, S=S, succ=succ, G=G, nodes=nodes, comp=comp, E=E, N=N, lent=lent, rent=rent, K=K, proc=proc)
    out('  walk graph %d nodes, glider %d, %d strongly connected parts with cycles (all negative)'
        % (len(succ), len(G), ncyc))
    return 'pass' + (' (with cycles)' if ncyc else '')

if __name__ == '__main__':
    args = sys.argv[1:]
    K = 11; D = 3; mir = False
    while args and args[0].startswith('-') and '_' not in args[0]:
        a = args.pop(0)
        if a.startswith('-K'): K = int(a[2:])
        elif a.startswith('-D'): D = int(a[2:])
        elif a == '--mirror': mir = True
    for spec in args:
        print(spec, '(mirrored)' if mir else '', end=': ')
        print(analyze(mirror(spec) if mir else spec, K, D, out=lambda s: print('\n' + s, end='')))
