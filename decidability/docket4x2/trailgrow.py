#!/usr/bin/env python3
"""A finer check 2 for the blank half of a trail table: growth, rank, strata.

Notes: ../targets/4x2-trail.md, sections 4 and 5. Typed's check 2 allows, in
a run on a cell, a visit without a nest only before any visit that may
lengthen the word. Here each visit gets a bound on how many cells it can add
to the word (the least fixed point, capped at 6), and the visits without a
nest are cut into strata, the strongly connected components of the graph of
calls among them, numbered callee first. A call to a lower stratum is free; a
call inside the stratum may come after visits that added nothing, or one cell
if it is lower in an order on visits (no cycle among those constraints inside
a stratum): induction on the stratum, the length, then that order. Lean:
`lean/Utmost/Grow.lean`, which `trailcert.py` writes certificates for.

    trailgrow.py FILE [LIMIT]     FILE one machine a line, first field the spec
"""
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trail import find, BLANK
from trailground import comps_of, ground

INF = 10 ** 9

def ground2(s, CAP=6, cols=False):
    comps = comps_of(s)
    keys = {(c['t'], c['q']) for c in comps}
    # nest as Typed
    nest = {}
    while True:
        add = {}
        for k in keys:
            if k in nest:
                continue
            best = 0
            for c in comps:
                if (c['t'], c['q']) != k or c['ans'][0] == 'N' or not c['calls']:
                    continue
                if any(cl not in nest for cl in c['calls']):
                    best = None
                    break
                best = max(best, 1 + max(nest[cl] for cl in c['calls']))
            if best is not None:
                add[k] = best
        if not add:
            break
        nest.update(add)
    # growth: least fixed point, capped
    g = {k: 0 for k in keys}
    changed = True
    while changed:
        changed = False
        for c in comps:
            if c['ans'][0] != 'R':
                continue
            k = (c['t'], c['q'])
            S = sum(g[cl] for cl in c['calls'])
            if S >= INF:
                v = INF
            else:
                extra = 1 if (c['x'] == 0 and c['t0'] == 0 and not (S == 0 and c['cell'] == 0)) else 0
                v = S + extra
                if v > CAP:
                    v = INF
            if v > g[k]:
                g[k] = v
                changed = True
    # calls without a nest, with the running growth S before each
    why = set()
    calls = []
    for c in comps:
        if c['ans'][0] == 'N':
            continue
        k = (c['t'], c['q'])
        if k in nest and any(nest.get(cl, INF) >= nest[k] for cl in c['calls']):
            why.add('depth')
        S = 0
        for cl in c['calls']:
            if cl not in nest:
                calls.append((k, cl, S))
            S = min(INF, S + g[cl])
    # strata: strongly connected components of the call graph (Tarjan, which
    # numbers a component after every component it reaches: callee first)
    adj = {k: set() for k in keys}
    for k, cl, S in calls:
        adj[k].add(cl)
    index, low, onst, stack, stratum = {}, {}, set(), [], {}
    count = [0, 0]
    def scc(v):
        index[v] = low[v] = count[0]
        count[0] += 1
        stack.append(v)
        onst.add(v)
        for w in adj[v]:
            if w not in index:
                scc(w)
                low[v] = min(low[v], low[w])
            elif w in onst:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            while True:
                w = stack.pop()
                onst.discard(w)
                stratum[w] = count[1]
                if w == v:
                    break
            count[1] += 1
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 10 * len(keys) + 1000))
    for k in sorted(keys):
        if k not in index:
            scc(k)
    # inside a stratum: S == 0 free; S == 1 needs rank(call) < rank(k); else fail
    edges = {k: set() for k in keys}
    for k, cl, S in calls:
        if stratum[cl] < stratum[k]:
            continue
        assert stratum[cl] == stratum[k]
        if S == 1:
            edges[k].add(cl)
        elif S >= 2:
            why.add('grow')
    # acyclic?
    state = {}
    def dfs(u):
        state[u] = 1
        for v in edges[u]:
            if state.get(v) == 1:
                return False
            if v not in state and not dfs(v):
                return False
        state[u] = 2
        return True
    for k in keys:
        if k not in state and not dfs(k):
            why.add('rank-cycle')
            break
    for q in range(s.m):
        if (0, q) in s.ans and s.ans[(0, q)][0] != 'N':
            r = s.v(q, (), BLANK)
            if r[0] == 'N':
                why.add('anchor')
    if cols:
        # what trailcert.py emits for lean/Utmost/Grow.lean: the growth capped
        # at 2 (2: two cells or more, or unbounded; the checks only tell 0, 1
        # and more apart), a rank falling along every edge (longest path), and
        # the strata
        rank = {}
        def rk(u):
            if u not in rank:
                rank[u] = 1 + max(rk(v) for v in edges[u]) if edges[u] else 0
            return rank[u]
        if 'rank-cycle' not in why:
            for k in keys:
                rk(k)
        return sorted(why), nest, {k: min(v, 2) for k, v in g.items()}, rank, stratum
    return sorted(why)

if __name__ == '__main__':
    path = sys.argv[1]
    lim = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9
    tally = {}
    n = 0
    t0 = time.time()
    shown = {}
    for line in open(path):
        spec = line.split()[0]
        if spec == 'machine':
            continue
        res = None
        for side in 'LR':
            s, why = find(spec, side, 120)
            if s is None:
                continue
            r1 = ground(s)[0]
            r2 = ground2(s)
            res = ('pass' if not r1 else 'cond') + '->' + ('pass2' if not r2 else '+'.join(r2))
            if not r2:
                break
        res = res or 'no'
        tally[res] = tally.get(res, 0) + 1
        if shown.get(res, 0) < 2 and res not in ('pass->pass2', 'no'):
            print(spec, res)
            shown[res] = shown.get(res, 0) + 1
        n += 1
        if n >= lim:
            break
    print(n, tally, '%.0f s' % (time.time() - t0))
