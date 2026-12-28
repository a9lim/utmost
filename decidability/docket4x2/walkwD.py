#!/usr/bin/env python3
"""walkw.py with the part below summarized by an automaton read from the far end, and a
measure that automaton weighs (prototype).

Notes: ../targets/4x2-walk-precision.md. A key (q, p, s) stands for p X with D(X) = s, where
D reads X from its far end (D(x X) = delta(D(X), x), D(blank) = s0, delta(s0, 0) = s0), as in
walkabsD.py. The measure of X is the sum of the weights wt(D(X'), x) over its cells x, X'
being what lies below that cell (wt(s0, 0) = 0, so blanks weigh nothing). Reading the top
cell x of X, where X = x X' and D(X') = s', changes the measure by -wt(s', x); cutting a cell
c onto X changes it by +wt(D(X), c). Both are exact given the states, so outcome bounds are
exact per derivation, and the walk check is walkw.py's: every cycle outside the glider has
negative weight. walkw.py is the one-state automaton with wt(1) = 1.

A measure is given as -M name; see MEASURES.
"""
import sys, itertools
from walkabs import table, mirror
from walkref import tc_tail_set

MEASURES = {
    # name: (states, s0, delta, wt)
    'ones': ([0], 0, {(0, 0): 0, (0, 1): 0}, {(0, 0): 0, (0, 1): 1}),
    # the 1s of the last run of 1s in the support (0 blank so far, 1 in that run, 2 above it)
    'lastrun': ([0, 1, 2], 0, {(0, 0): 0, (0, 1): 1, (1, 1): 1, (1, 0): 2, (2, 0): 2, (2, 1): 2},
                {(0, 0): 0, (0, 1): 1, (1, 1): 1, (1, 0): 0, (2, 0): 0, (2, 1): 0}),
    # the cells of the support (blank or not)
    'support': ([0, 1], 0, {(0, 0): 0, (0, 1): 1, (1, 0): 1, (1, 1): 1},
                {(0, 0): 0, (0, 1): 1, (1, 0): 1, (1, 1): 1}),
    # the 0s inside the support
    'zeros': ([0, 1], 0, {(0, 0): 0, (0, 1): 1, (1, 0): 1, (1, 1): 1},
              {(0, 0): 0, (0, 1): 0, (1, 0): 1, (1, 1): 0}),
    # the cells below the topmost... (0 blank, 1 seen a 1): 1s and 0s above the last 1, 1s weigh 2
    'ones2zeros1': ([0, 1], 0, {(0, 0): 0, (0, 1): 1, (1, 0): 1, (1, 1): 1},
                    {(0, 0): 0, (0, 1): 2, (1, 0): 1, (1, 1): 2}),
}

def analyze(spec, K, meas, D=3, out=print, tails=tc_tail_set):
    T, m = table(spec)
    S_ = 'ABCDEFGH'
    states, s0, delta, wt = MEASURES[meas]
    pred = {}
    for (s, x), t in delta.items(): pred.setdefault(t, []).append((x, s))
    INF = D + 1; LOW = -INF - 1
    def add(a, b):
        if a >= INF or b >= INF: return INF
        s = a + b
        return INF if s > D else max(s, -D)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
    R, base = tails(T, lent)
    if R is None: return 'V fails: ' + base
    S = {}; deps = {}; work = []; inwork = set()
    def get(key, reader):
        if key not in S:
            q, p, s = key
            S[key] = {o: 0 for o in base[q]} if (p == () and s == s0) else {}
            deps[key] = set(); work.append(key); inwork.add(key)
        if reader is not None: deps[key].add(reader)
        return S[key]
    def heads(p, s):
        if p: return [(p[0], p[1:], s, 0)]
        return [(x, (), s2, -wt[(s2, x)]) for x, s2 in pred.get(s, [])]
    def cut(word, s, d):
        while len(word) > K:
            c = word[-1]; d = add(d, wt[(s, c)]); s = delta[(s, c)]; word = word[:-1]
        return word, s, d
    def proc(q, x, rest, s, d0, reader):
        res = {}; todo = [(q, x, rest, s, d0)]; best = {}
        while todo:
            q1, x1, r1, s1, d1 = todo.pop()
            st = (q1, x1, r1, s1)
            if best.get(st, LOW) >= d1: continue
            best[st] = d1
            a = T[(q1, x1)]
            if a is None: res[None] = 0; continue
            w, dr, q2 = a
            if dr == 'R':
                word, s2, d2 = cut((w,) + r1, s1, d1)
                o = (q2, word, s2)
                if res.get(o, LOW) < d2: res[o] = d2
                continue
            for o, d in list(get((q2, r1, s1), reader).items()):
                if o is None or o == 'E': res[o] = 0; continue
                todo.append((o[0], w, o[1], o[2], add(d1, d)))
        return res
    starts = [(q, (), s) for q in rent for s in states]
    while True:
        while work:
            key = work.pop(); inwork.discard(key)
            q, p, s = key; ch = False
            for x, rest, s2, d0 in heads(p, s):
                for o, d in proc(q, x, rest, s2, d0, key).items():
                    if S[key].get(o, LOW) < d: S[key][o] = d; ch = True
            if ch:
                for k in deps[key]:
                    if k not in inwork: work.append(k); inwork.add(k)
        succ = {}; todo = list(starts); seen = set(starts)
        while todo:
            u = todo.pop()
            succ[u] = proc(u[0], 0, u[1], u[2], 0, None)
            for v in succ[u]:
                if v is None or v == 'E' or v in seen: continue
                seen.add(v); todo.append(v)
        if not work: break
    G = set(succ); changed = True
    while changed:
        changed = False
        for u in list(G):
            if any(v is None or v == 'E' or v not in G for v in succ[u]):
                G.discard(u); changed = True
    nodes = [u for u in succ if u not in G]
    idx = {u: i for i, u in enumerate(nodes)}
    E = [(idx[u], idx[v], d) for u in nodes for v, d in succ[u].items()
         if not (v is None or v == 'E' or v in G)]
    N = len(nodes) + 1
    # Bellman-Ford over the whole graph: a positive cycle in d*N+1 means a cycle of weight >= 0
    if any(d >= INF for a, b, d in E):
        # an unbounded edge is fine only off cycles: check by SCC
        pass
    adj = {}
    for a, b, d in E: adj.setdefault(a, []).append(b)
    # SCCs
    index = {}; low = {}; onst = set(); st = []; comp = {}; nc = [0]; cnt = [0]
    sys.setrecursionlimit(1000000)
    def strong(v):
        index[v] = low[v] = cnt[0]; cnt[0] += 1; st.append(v); onst.add(v)
        for w in adj.get(v, []):
            if w not in index: strong(w); low[v] = min(low[v], low[w])
            elif w in onst: low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            while True:
                w = st.pop(); onst.discard(w); comp[w] = nc[0]
                if w == v: break
            nc[0] += 1
    for v in range(len(nodes)):
        if v not in index: strong(v)
    inner = {}
    for a, b, d in E:
        if comp[a] == comp[b]: inner.setdefault(comp[a], []).append((a, b, d))
    for c, es in inner.items():
        if any(d >= INF for a, b, d in es): return 'fails at K=%d (%s): an unbounded edge on a cycle' % (K, meas)
        mem = {a for a, b, d in es} | {b for a, b, d in es}
        dist = {v: 0 for v in mem}; upd = True
        for it in range(len(mem) + 1):
            upd = False
            for a, b, d in es:
                nd = dist[a] + d * N + 1
                if nd > dist[b]: dist[b] = nd; upd = True
            if not upd: break
        if upd: return 'fails at K=%d (%s): a cycle of weight >= 0' % (K, meas)
    out('  walk graph %d nodes, glider %d, %d parts with cycles' % (len(succ), len(G), len(inner)))
    return 'pass' + (' (with cycles)' if inner else '')

if __name__ == '__main__':
    args = sys.argv[1:]
    K = 11; meas = 'ones'; mir = False
    while args and args[0].startswith('-') and '_' not in args[0]:
        a = args.pop(0)
        if a.startswith('-K'): K = int(a[2:])
        elif a.startswith('-M'): meas = a[2:]
        elif a == '--mirror': mir = True
    for spec in args:
        print(spec, '(mirrored)' if mir else '', end=': ')
        print(analyze(mirror(spec) if mir else spec, K, meas, out=lambda s: print('\n' + s, end='')))
