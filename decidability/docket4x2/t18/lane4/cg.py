#!/usr/bin/env python3
"""Class graph of T18 over two side automata (Mitm semantics), the greatest closed
non-halting set N, and whether a unit-weight Span potential exists (no cycle outside N
through a step that lengthens the tape)."""
import sys
from collections import deque

SPEC = '1LA0LB_0LC---_0RD0RA_1RC0RC'


def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(2):
            c = row[3 * s:3 * s + 3]
            T[q, s] = None if c[0] == '-' else (int(c[0]), 1 if c[1] == 'R' else -1, ord(c[2]) - 65)
    return T


def build(init, step):
    """BFS a DFA from semantic state `init` (state 0 = nothing nonblank read, must stay on 0)."""
    idx = {init: 0}
    states = [init]
    d = []
    i = 0
    while i < len(states):
        st = states[i]
        row = []
        for x in (0, 1):
            nx = step(st, x)
            if nx not in idx:
                idx[nx] = len(states)
                states.append(nx)
            row.append(idx[nx])
        d.append(row)
        i += 1
    assert d[0][0] == 0
    for a in range(len(d)):
        for x in (0, 1):
            if (a, x) != (0, 0):
                assert d[a][x] != 0, ('state 0 not exactly blank', states[a], x)
    return d, states


def graph(T, dL, dR):
    kL, kR = len(dL), len(dR)
    M = 4
    def cid(a, q, s, b):
        return ((a * M + q) * 2 + s) * kR + b
    n = kL * M * 2 * kR
    succ = [[] for _ in range(n)]
    halting = [False] * n
    for q in range(M):
        for s in range(2):
            act = T[q, s]
            if act is None:
                for a in range(kL):
                    for b in range(kR):
                        halting[cid(a, q, s, b)] = True
                continue
            w, dd, q2 = act
            if dd == 1:
                for a in range(kL):
                    for b2 in range(kR):
                        for x in (0, 1):
                            src = cid(a, q, s, dR[b2][x])
                            dst = cid(dL[a][w], q2, x, b2)
                            gain = 0 if (a == 0 and w == 0) else 1
                            lose = 0 if (b2 == 0 and x == 0) else 1
                            succ[src].append((dst, gain - lose))
            else:
                for a2 in range(kL):
                    for x in (0, 1):
                        for b in range(kR):
                            src = cid(dL[a2][x], q, s, b)
                            dst = cid(a2, q2, x, dR[b][w])
                            gain = 0 if (b == 0 and w == 0) else 1
                            lose = 0 if (a2 == 0 and x == 0) else 1
                            succ[src].append((dst, gain - lose))
    for i in range(n):
        succ[i] = list(set(succ[i]))
    return n, succ, halting, cid


def greatest_closed(n, succ, halting):
    pred = [[] for _ in range(n)]
    for u in range(n):
        for v, _ in succ[u]:
            pred[v].append(u)
    inN = [not h for h in halting]
    dq = deque(i for i in range(n) if not inN[i])
    while dq:
        v = dq.popleft()
        for u in pred[v]:
            if inN[u]:
                inN[u] = False
                dq.append(u)
    return inN


def reachable_classes(n, succ, starts):
    seen = [False] * n
    dq = deque(starts)
    for s in starts:
        seen[s] = True
    while dq:
        u = dq.popleft()
        for v, _ in succ[u]:
            if not seen[v]:
                seen[v] = True
                dq.append(v)
    return seen


def sccs(n, succ, alive):
    """Tarjan, iterative, on alive nodes."""
    index = [None] * n
    low = [0] * n
    onst = [False] * n
    st = []
    comp = [-1] * n
    c = 0
    counter = 0
    for root in range(n):
        if not alive[root] or index[root] is not None:
            continue
        work = [(root, 0)]
        while work:
            v, i = work.pop()
            if i == 0:
                index[v] = low[v] = counter
                counter += 1
                st.append(v)
                onst[v] = True
            recurse = False
            sv = succ[v]
            while i < len(sv):
                w = sv[i][0]
                i += 1
                if not alive[w]:
                    continue
                if index[w] is None:
                    work.append((v, i))
                    work.append((w, 0))
                    recurse = True
                    break
                elif onst[w]:
                    low[v] = min(low[v], index[w])
            if recurse:
                continue
            if low[v] == index[v]:
                while True:
                    w = st.pop()
                    onst[w] = False
                    comp[w] = c
                    if w == v:
                        break
                c += 1
            if work:
                u, _ = work[-1]
                low[u] = min(low[u], low[v])
    return comp, c


def analyse(dL, dR, verbose=True, sL=None, sR=None):
    T = parse(SPEC)
    n, succ, halting, cid = graph(T, dL, dR)
    inN = greatest_closed(n, succ, halting)
    alive = [not x for x in inN]
    comp, nc = sccs(n, succ, alive)
    bad = []
    for u in range(n):
        if not alive[u]:
            continue
        for v, wgt in succ[u]:
            if alive[v] and wgt > 0 and comp[u] == comp[v]:
                bad.append((u, v))
    kL, kR = len(dL), len(dR)
    def dec(i):
        b = i % kR; r = i // kR; s = r % 2; r //= 2; q = r % 4; a = r // 4
        return (sL[a] if sL else a, 'ABCD'[q], s, sR[b] if sR else b)
    if verbose:
        print('kL', kL, 'kR', kR, 'classes', n, 'N', sum(inN), 'growth edges in cycles', len(bad))
        for u, v in bad[:10]:
            print('  ', dec(u), '->', dec(v))
    return dict(n=n, succ=succ, inN=inN, comp=comp, bad=bad, dec=dec, cid=cid)


def potential(res):
    """Longest path in +1 edges over the DAG of SCCs (non-N); requires no bad edges.
    Weights -1 are treated as 0 (conservative)."""
    n, succ, inN, comp = res['n'], res['succ'], res['inN'], res['comp']
    alive = [not x for x in inN]
    nc = max(comp) + 1
    members = [[] for _ in range(nc)]
    for u in range(n):
        if alive[u]:
            members[comp[u]].append(u)
    # Tarjan numbers SCCs in reverse topological order: successors first.
    gc = [0] * nc
    for c in range(nc):
        best = 0
        for u in members[c]:
            for v, w in succ[u]:
                if alive[v] and comp[v] != c:
                    best = max(best, gc[comp[v]] + max(w, 0))
                elif alive[v] and comp[v] == c:
                    assert w <= 0
        gc[c] = best
    g = [gc[comp[u]] if alive[u] else 0 for u in range(n)]
    return g


if __name__ == '__main__':
    pass


def cycle_path(res, u, v, limit=200000):
    """Shortest path v -> u among non-N classes (BFS), as decoded classes."""
    n, succ, inN = res['n'], res['succ'], res['inN']
    prev = {v: None}
    dq = deque([v])
    while dq:
        x = dq.popleft()
        if x == u:
            break
        for y, _ in succ[x]:
            if not inN[y] and y not in prev:
                prev[y] = x
                dq.append(y)
    if u not in prev:
        return None
    path = []
    x = u
    while x is not None:
        path.append(x)
        x = prev[x]
    path.reverse()
    return path


def show_cycle(res, k=0):
    u, v = res['bad'][k]
    p = cycle_path(res, u, v)
    print('cycle through growth', res['dec'](u), '->', res['dec'](v), 'length', len(p) if p else None)
    if p:
        wts = {}
        for i in range(len(p) - 1):
            w = [wt for (y, wt) in res['succ'][p[i]] if y == p[i + 1]]
            print('   ', res['dec'](p[i]), max(w))
        print('   ', res['dec'](p[-1]))


def potential_bf(res, cap=60, maxit=100000):
    """Least g >= 0 with g[src] >= g[dst] + w on every edge between non-N classes, by
    vectorized iteration. Returns (g, ok); ok False when some value passes `cap`
    (a positive cycle, or a potential larger than the cap)."""
    import numpy as np
    n, succ, inN = res['n'], res['succ'], res['inN']
    S, D, W = [], [], []
    for u in range(n):
        if inN[u]:
            continue
        for v, w in succ[u]:
            if not inN[v]:
                S.append(u); D.append(v); W.append(w)
    S = np.array(S, dtype=np.int64); D = np.array(D, dtype=np.int64); W = np.array(W, dtype=np.int64)
    g = np.zeros(n, dtype=np.int64)
    for it in range(maxit):
        cand = g[D] + W
        g2 = g.copy()
        np.maximum.at(g2, S, cand)
        if np.array_equal(g2, g):
            return g, True, it
        g = g2
        if g.max() > cap:
            return g, False, it
    return g, False, maxit


def worst_path(res, g, start, steps=200):
    """Follow tight edges (g[src] == g[dst] + w) greedily from start, to see what pays."""
    succ, inN, dec = res['succ'], res['inN'], res['dec']
    u = start
    out = []
    for _ in range(steps):
        nxt = None
        for v, w in succ[u]:
            if not inN[v] and g[u] == g[v] + w and (w > 0 or nxt is None):
                nxt = (v, w)
                if w > 0:
                    break
        if nxt is None:
            break
        out.append((dec(u), int(g[u]), nxt[1]))
        u = nxt[0]
    return out


def positive_cycle(res, rounds=4000):
    """Bellman-Ford with parents; returns a positive cycle (list of (class, weight)) or None."""
    import numpy as np
    n, succ, inN = res['n'], res['succ'], res['inN']
    S, D, W = [], [], []
    for u in range(n):
        if inN[u]:
            continue
        for v, w in succ[u]:
            if not inN[v]:
                S.append(u); D.append(v); W.append(w)
    S = np.array(S, dtype=np.int64); D = np.array(D, dtype=np.int64); W = np.array(W, dtype=np.int64)
    g = np.zeros(n, dtype=np.int64)
    par = np.full(n, -1, dtype=np.int64)   # edge index that set g[u]
    for it in range(rounds):
        cand = g[D] + W
        # best candidate per source
        order = np.lexsort((cand, S))
        # last of each group is max
        last = np.ones(len(order), dtype=bool)
        last[:-1] = S[order[:-1]] != S[order[1:]]
        idx = order[last]
        src = S[idx]
        better = cand[idx] > g[src]
        if not better.any():
            return None
        g[src[better]] = cand[idx][better]
        par[src[better]] = idx[better]
    # walk parents from the node with max g
    u = int(np.argmax(g))
    for _ in range(n):
        e = par[u]
        if e < 0:
            return None
        u = int(D[e])
    # now u is on a cycle
    cyc = []
    start = u
    while True:
        e = par[u]
        cyc.append((res['dec'](u), int(W[e])))
        u = int(D[e])
        if u == start:
            break
    return cyc
