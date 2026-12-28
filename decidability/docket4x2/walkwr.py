#!/usr/bin/env python3
"""walkw.py with a run below the prefix left out of the count (prototype, not Lean).

Notes: ../targets/4x2-blocks.md. A walk node whose prefix p (K cells) is periodic with a
least period r <= Rmax, K / 2 measures the part X below it by the 1s of X past the longest
start of X that continues p's period: the top run's own cells are free, so a walk that
grows a periodic run on top while eating what lies under it goes down. Table keys carry
the state of X: 'P' (plain, every 1 counts) or the block the run below continues with.
Reading a cell of X that continues the run costs nothing and moves the block on; one that
breaks it ends the run (plain from there, a 1 counts -1). A cell cut back onto X that
continues the run backwards costs nothing; one that does not leaves an unbounded count
unless the run is blank. A step's bound counts for the node it reaches if the state it
ends in is plain, blank, or the run that node's prefix opens.

python3 walkwr.py [-K8] [-D20] [-R4] [--mirror] SPEC...
"""
import sys
from walkabs import table, mirror
from walkref import tc_tail_set

def analyze(spec, K, D=20, out=print, tails=tc_tail_set, ret=False, Rmax=4):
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
    def canon(p):
        """the run state a node's prefix p opens: the last r cells, for the least period
        r <= Rmax, K / 2 of p (P: none, or p shorter than K)"""
        if len(p) < K: return 'P'
        for r in range(1, min(Rmax, K // 2) + 1):
            if all(p[i] == p[i - r] for i in range(r, K)): return p[K - r:]
        return 'P'
    def push(s, c):
        """a cell c cut off the bottom of the prefix onto the part below, in state s"""
        if s == 'P': return 'P', c
        if c == s[-1]: return (c,) + s[:-1], 0
        if not any(s): return 'P', c
        return 'P', INF
    S = {}; deps = {}; work = []; inwork = set()
    def get(key, reader):
        if key not in S:
            S[key] = {}
            if key[1] == ():
                for o in base[key[0]]: S[key][o] = 0
            deps[key] = set(); work.append(key); inwork.add(key)
        if reader is not None: deps[key].add(reader)
        return S[key]
    def heads(p, s):
        if p: return [(p[0], p[1:], s, 0)]
        if s == 'P': return [(0, (), 'P', 0), (1, (), 'P', -1)]
        b = s[0]
        return [(b, (), s[1:] + (b,), 0), (1 - b, (), 'P', -(1 - b))]
    def proc(q, x, rest, s, d0, reader):
        res = {}; todo = [(q, x, rest, s, d0)]; best = {}
        while todo:
            q1, x1, r1, s1, d1 = todo.pop()
            st = (q1, x1, r1, s1)
            if best.get(st, LOW) >= d1: continue
            best[st] = d1
            a = T[(q1, x1)]
            if a is None:
                res[None] = 0; continue
            w, dr, q2 = a
            if dr == 'R':
                word = (w,) + r1; d2 = d1; s2 = s1
                if len(word) > K:
                    s2, dd = push(s1, word[K]); d2 = add(d2, dd); word = word[:K]
                o = (q2, word, s2)
                if res.get(o, LOW) < d2: res[o] = d2
                continue
            for o, d in list(get((q2, r1, s1), reader).items()):
                if o is None or o == 'E': res[o] = 0; continue
                todo.append((o[0], w, o[1], o[2], add(d1, d)))
        return res
    def settle():
        while work:
            key = work.pop(); inwork.discard(key)
            q, p, s = key; ch = False
            for x, rest, s1, d0 in heads(p, s):
                for o, d in proc(q, x, rest, s1, d0, key).items():
                    if S[key].get(o, LOW) < d: S[key][o] = d; ch = True
            if ch:
                for k in deps[key]:
                    if k not in inwork: work.append(k); inwork.add(k)
    def edge(u, o, d):
        """the bound on the step into node o[:2] from its outcome state o[2]"""
        c = canon(o[1]); s = o[2]
        if s == c or s == 'P' or not any(s): return d
        return INF
    starts = [(q, ()) for q in rent]
    while True:
        succ = {}; todo = list(starts); seen = set(starts)
        while todo:
            u = todo.pop()
            outs = proc(u[0], 0, u[1], canon(u[1]), 0, None)
            succ[u] = {}
            for o, d in outs.items():
                if o is None or o == 'E': succ[u][o] = 0; continue
                v = o[:2]; e = edge(u, o, d)
                if succ[u].get(v, LOW) < e: succ[u][v] = e
                if v not in seen: seen.add(v); todo.append(v)
        if not work: break
        settle()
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
    K = 8; D = 20; mir = False; Rmax = 4
    while args and args[0].startswith('-') and '_' not in args[0]:
        a = args.pop(0)
        if a.startswith('-K'): K = int(a[2:])
        elif a.startswith('-D'): D = int(a[2:])
        elif a.startswith('-R'): Rmax = int(a[2:])
        elif a == '--mirror': mir = True
    for spec in args:
        print(spec, '(mirrored)' if mir else '', end=': ')
        print(analyze(mirror(spec) if mir else spec, K, D, out=lambda s: print('\n' + s, end=''), Rmax=Rmax))
