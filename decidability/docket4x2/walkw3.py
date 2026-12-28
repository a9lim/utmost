#!/usr/bin/env python3
"""The ranked walk (walkw.py) on run tokens (walkabs3.py): a prototype, not Lean.

Notes: ../targets/4x2-blocks.md. A key is a state and at most K tokens (a symbol, or a run
b^n of a block b with n >= c, n = k mod P), standing for the words whose first cells the
tokens match, anything below. Every outcome carries a bound on how the 1s below the cells
the tokens match change: reading the first cell of an empty key takes a 1 out of the part
below, a token cut off the end past K puts its 1s back (a run of a block with a 1 in it:
no bound). The walk over blanks may cycle outside the glider if every cycle loses. With a
top run of zeros, say, kept as one token, a walk that pushes zeros on top and eats the word
below is ranked by the 1s of what it eats.

python3 walkw3.py [-K6] [-c3] [-P1] [-b0,1,10] [-D20] [--mirror] SPEC...
"""
import sys, itertools
from walkabs import table, mirror
from walkref import tc_tail_set
from walkabs3 import show_tok
import functools

def make(K, c, P, blocks, rp=10 ** 6):
    """walkabs3.make, with runs made or grown only among the first rp tokens"""
    blocks = [tuple(b) for b in blocks]
    def push(out, x):
        if x[0] == 'r':
            b, k = x[1], x[2]; L = len(b)
            while len(out) >= L and len(out) - L < rp and all(out[len(out) - L + h] == ('s', b[h]) for h in range(L)):
                del out[len(out) - L:]; k += 1
            if out and out[-1][0] == 'r' and out[-1][1] == b:
                k += out.pop()[2]
            out.append(('r', b, k % P)); return
        out.append(x)
        for b in blocks:
            L = len(b)
            if len(out) >= L + 1 and out[-L - 1][0] == 'r' and out[-L - 1][1] == b and \
                    all(out[len(out) - L + h] == ('s', b[h]) for h in range(L)):
                del out[len(out) - L:]; out[-1] = ('r', b, (out[-1][2] + 1) % P); return
        for b in blocks:
            L = len(b) * c
            bb = b * c
            if len(out) >= L and len(out) - L < rp and all(out[len(out) - L + h] == ('s', bb[h]) for h in range(L)):
                del out[len(out) - L:]
                push(out, ('r', b, c % P)); return
    @functools.lru_cache(maxsize=None)
    def norm(t):
        out = []
        for x in t:
            push(out, x)
        return tuple(out[:K])
    def heads(a):
        if not a: return [(0, ()), (1, ())]
        x, rest = a[0], a[1:]
        if x[0] == 's': return [(x[1], rest)]
        _, b, k = x
        lead = tuple(('s', y) for y in b[1:])
        hs = [(b[0], lead + (('r', b, (k - 1) % P),) + rest)]
        if (c - k) % P == 0:
            hs.append((b[0], lead + tuple(('s', y) for y in b * (c - 1)) + rest))
        return hs
    return norm, heads

def analyze(spec, K, c, P, blocks, D=20, out=print, maxkeys=100000, tails=tc_tail_set, rp=10 ** 6):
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
    norm0, heads0 = make(10 ** 6, c, P, blocks, rp)
    def ones(tok):
        if tok[0] == 's': return tok[1]
        return INF if any(tok[1]) else 0
    def normcut(t):
        full = norm0(t)
        d = 0
        for tok in full[K:]: d = add(d, ones(tok))
        return full[:K], d
    def heads(p):
        if not p: return [(0, (), 0), (1, (), -1)]
        return [(x, r, 0) for x, r in heads0(p)]
    S = {}; deps = {}; work = []; inwork = set()
    def get(key, reader):
        if key not in S:
            if len(S) >= maxkeys: raise OverflowError
            S[key] = {o: 0 for o in base[key[0]]} if key[1] == () else {}
            deps[key] = set(); work.append(key); inwork.add(key)
        if reader is not None: deps[key].add(reader)
        return S[key]
    def proc(q, x, rest, d0, reader):
        res = {}; todo = [(q, x, rest, d0)]; best = {}
        while todo:
            q1, x1, r1, d1 = todo.pop()
            st = (q1, x1, r1)
            if best.get(st, LOW) >= d1: continue
            best[st] = d1
            a = T[(q1, x1)]
            if a is None: res[None] = 0; continue
            w, dr, q2 = a
            if dr == 'R':
                word, dc = normcut((('s', w),) + r1)
                o = (q2, word); d2 = add(d1, dc)
                if res.get(o, LOW) < d2: res[o] = d2
                continue
            k2 = (q2, norm0(r1)[:K])
            for o, d in list(get(k2, reader).items()):
                if o is None or o == 'E': res[o] = 0; continue
                todo.append((o[0], w, o[1], add(d1, d)))
        return res
    starts = [(q, ()) for q in rent]
    try:
        while True:
            while work:
                key = work.pop(); inwork.discard(key)
                q, p = key; ch = False
                for x, rest, d0 in heads(p):
                    for o, d in proc(q, x, rest, d0, key).items():
                        if S[key].get(o, LOW) < d: S[key][o] = d; ch = True
                if ch:
                    for k in deps[key]:
                        if k not in inwork: work.append(k); inwork.add(k)
            succ = {}; todo = list(starts); seen = set(starts)
            while todo:
                u = todo.pop()
                succ[u] = proc(u[0], 0, u[1], 0, None)
                for v in succ[u]:
                    if v is None or v == 'E' or v in seen: continue
                    seen.add(v); todo.append(v)
            if not work: break
    except OverflowError:
        return 'too many keys'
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
    sys.setrecursionlimit(1000000)
    adj = {}
    for a, b, d in E: adj.setdefault(a, []).append(b)
    index = {}; low = {}; onst = set(); st = []; comp = {}; cnt = [0, 0]
    def strong(v):
        index[v] = low[v] = cnt[0]; cnt[0] += 1; st.append(v); onst.add(v)
        for w in adj.get(v, []):
            if w not in index: strong(w); low[v] = min(low[v], low[w])
            elif w in onst: low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            while True:
                w = st.pop(); onst.discard(w); comp[w] = cnt[1]
                if w == v: break
            cnt[1] += 1
    for v in range(len(nodes)):
        if v not in index: strong(v)
    inner = {}
    for a, b, d in E:
        if comp[a] == comp[b]: inner.setdefault(comp[a], []).append((a, b, d))
    show = lambda u: S_[u[0]] + ':' + (' '.join(map(show_tok, u[1])) or '.')
    for cc, es in inner.items():
        if any(d >= INF for a, b, d in es):
            out('  unbounded: ' + ' '.join(show(nodes[a]) for a, b, d in es if d >= INF)[:200])
            return 'fails (unbounded edge)'
        mem = {a for a, b, d in es} | {b for a, b, d in es}
        dist = {v: 0 for v in mem}; upd = True
        for it in range(len(mem) + 1):
            upd = False
            for a, b, d in es:
                nd = dist[a] + d * N + 1
                if nd > dist[b]: dist[b] = nd; upd = True
            if not upd: break
        if upd:
            out('  cycle among: ' + ' '.join(show(nodes[v]) for v in list(mem)[:6]))
            return 'fails (cycle of weight >= 0)'
    out('  keys %d, walk %d, glider %d, ranked parts %d' % (len(S), len(succ), len(G), len(inner)))
    return 'pass' + (' (ranked)' if inner else '')

if __name__ == '__main__':
    args = sys.argv[1:]
    K = 6; c = 3; P = 1; D = 20; mir = False; blocks = ['0', '1']; rp = 10 ** 6
    while args and args[0].startswith('-') and '_' not in args[0]:
        a = args.pop(0)
        if a.startswith('-K'): K = int(a[2:])
        elif a.startswith('-c'): c = int(a[2:])
        elif a.startswith('-P'): P = int(a[2:])
        elif a.startswith('-D'): D = int(a[2:])
        elif a.startswith('-r'): rp = int(a[2:])
        elif a.startswith('-b'): blocks = a[2:].split(',')
        elif a == '--mirror': mir = True
    blocks = [tuple(int(ch) for ch in b) for b in blocks]
    for spec in args:
        print(spec, '(mirrored)' if mir else '', end=': ')
        print(analyze(mirror(spec) if mir else spec, K, c, P, blocks, D, out=lambda s: print('\n' + s, end=''), rp=rp))
