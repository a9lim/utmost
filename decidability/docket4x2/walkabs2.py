#!/usr/bin/env python3
"""walkabs.py with long runs of 0s kept by parity (prototype, not Lean).

Same argument as walkabs.py (conditions V, W, A there). The abstract left word is a
sequence of at most K tokens followed by an unknown tail: 0, 1, or Z0 / Z1, a run of
0s of length at least c that is even / odd. Words are normalized (adjacent 0-tokens
merged, a run of c or more explicit 0s becomes a Z token), which only enlarges the set
a word stands for, as truncation to K tokens does. A visit that enters Z_p reads one 0
and leaves Z_(1-p) below it (or c-1 explicit 0s, when c = p mod 2). The least fixpoint
is computed on demand, from the walk's start.
"""
import sys, functools
from walkabs import table, mirror, blank_visit, acyclic

Z0, Z1 = 2, 3

def make(K, c):
    def norm(t):
        out = []; e = 0; z = False; par = 0
        def flush():
            nonlocal e, z, par
            if z or e >= c: out.append(Z0 + ((e + par) % 2))
            else: out.extend([0] * e)
            e = 0; z = False; par = 0
        for x in t:
            if x == 0: e += 1
            elif x >= Z0: z = True; par += x - Z0
            else: flush(); out.append(1)
        flush()
        return tuple(out[:K])
    def heads(a):
        if not a: return [(0, ()), (1, ())]
        t, rest = a[0], a[1:]
        if t < Z0: return [(t, rest)]
        p = t - Z0
        hs = [(0, (Z0 + 1 - p,) + rest)]
        if c % 2 == p: hs.append((0, (0,) * (c - 1) + rest))
        return hs
    return norm, heads

def analyze(spec, K, c, out=print):
    T, m = table(spec)
    S_ = 'ABCDEFGH'
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
    base = {}
    for q in lent:
        b = blank_visit(T, q)
        if b not in 'HE': return 'V fails: visit from %s on blanks %s' % (S_[q], b)
        base[q] = None if b == 'H' else 'E'
    if not acyclic(T, lent, rent): return 'V fails: visit cell process has a cycle'
    if not acyclic(T, rent, rent): return 'W fails: walk cell process has a cycle'
    norm, heads = make(K, c)
    S = {}; deps = {}; work = []
    def get(key, reader):
        if key not in S:
            S[key] = {base[key[0]]} if key[1] == () else set()
            deps[key] = set(); work.append(key)
        if reader is not None: deps[key].add(reader)
        return S[key]
    def proc(q, x, rest, reader):
        res = set(); todo = [(q, x, rest)]; done = set()
        while todo:
            st = todo.pop()
            if st in done: continue
            done.add(st); q1, x1, r1 = st
            a = T[(q1, x1)]
            if a is None: res.add(None); continue
            w, d, q2 = a
            if d == 'R': res.add((q2, norm((w,) + r1))); continue
            for o in list(get((q2, norm(r1)), reader)):
                if o is None or o == 'E': res.add(o); continue
                todo.append((o[0], w, o[1]))
        return res
    def evaluate(key):
        q, p = key; new = set()
        for x, rest in heads(p): new |= proc(q, x, rest, key)
        return new
    # walk graph, interleaved with the fixpoint: recompute until nothing changes
    starts = [(q, ()) for q in rent]
    rounds = 0
    while True:
        rounds += 1
        while work:
            key = work.pop()
            new = evaluate(key)
            if not new <= S[key]:
                S[key] |= new
                work.extend(deps[key])
        succ = {}; todo = list(starts); seen = set(starts)
        while todo:
            u = todo.pop()
            succ[u] = proc(u[0], 0, u[1], None)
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
    color = {}; cyc = []
    def dfs(u):
        color[u] = 1
        for v in succ[u]:
            if v is None or v == 'E' or v in G: continue
            if color.get(v) == 1: cyc.extend([v, u]); return False
            if v not in color and not dfs(v): cyc.append(u); return False
        color[u] = 2
        return True
    tok = lambda t: '01zZ'[t]
    show = lambda u: S_[u[0]] + ':' + (''.join(map(tok, u[1])) or '.')
    if not all(dfs(s) for s in starts if s not in G):
        out('  cycle: ' + ' <- '.join(show(x) for x in cyc[:8]))
        return 'A fails at K=%d c=%d' % (K, c)
    @functools.lru_cache(None)
    def depth(u):
        if u in G: return 0
        return 1 + max([depth(v) for v in succ[u] if v is not None and v != 'E'] + [0])
    out('  %d visit keys, %d outcomes; walk graph %d nodes, glider %d nodes, at most %d steps to it'
        % (len(S), sum(len(v) for v in S.values()), len(succ), len(G), max(depth(s) for s in starts)))
    out('  glider: ' + ' '.join(sorted(show(u) for u in G)[:24]) + (' ...' if len(G) > 24 else ''))
    return 'pass'

if __name__ == '__main__':
    args = sys.argv[1:]
    K = 8; c = 3; mir = False
    while args and (args[0].startswith('-K') or args[0].startswith('-c') or args[0] == '--mirror'):
        a = args.pop(0)
        if a.startswith('-K'): K = int(a[2:])
        elif a.startswith('-c'): c = int(a[2:])
        elif a == '--mirror': mir = True
    for spec in args:
        print(spec, '(mirrored)' if mir else '', end=': ')
        print(analyze(mirror(spec) if mir else spec, K, c, out=lambda s: print('\n' + s, end='')))
