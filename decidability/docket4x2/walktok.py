#!/usr/bin/env python3
"""The walk over blanks on run-token words with relational tails and fresh reads (prototype).

Notes: ../targets/4x2-walk-precision.md. V and W as in walkabs.py. An abstract left word is
(t, tail): a word of tokens t (a symbol, or a run b^n of a block b with n >= c, n = k mod P),
then a tail that is F (the original word's cells no step has read yet), B (blank) or U
(anything). A visit's outcome is relational: it leaves (t', the same tail), where t' holds
every cell it read and wrote, normalized into runs; only when t' passes Kmax tokens is it cut
and the tail becomes U. An outcome also records whether the visit read a fresh cell.

The walk graph's nodes are (state, t, tail). It passes if, outside the glider G (the
greatest closed set with no halt or escape):
  - nodes with tail U or B have no cycle;
  - among nodes with tail F, every cycle takes a step that reads a fresh cell, and the node
    (t, B) of every (t, F) passes the B check.
A real word is t followed by its unread cells X. While X is not blank a fresh read shortens
its support, and once it is blank the run is one of the (t, B) nodes'. So every run halts,
escapes or meets G.
"""
import sys, functools
from walkabs import table, mirror, tail_set, acyclic

def make(Kmax, c, P, blocks):
    blocks = [tuple(b) for b in blocks]
    def push(out, x):
        if x[0] == 'r':
            b, k = x[1], x[2]; L = len(b)
            while len(out) >= L and all(out[len(out) - L + h] == ('s', b[h]) for h in range(L)):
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
            L = len(b) * c; bb = b * c
            if len(out) >= L and all(out[len(out) - L + h] == ('s', bb[h]) for h in range(L)):
                del out[len(out) - L:]
                push(out, ('r', b, c % P)); return
    @functools.lru_cache(None)
    def norm(t, tail):
        out = []
        for x in t: push(out, x)
        if len(out) > Kmax: return tuple(out[:Kmax]), 'U'
        return tuple(out), tail
    def heads(t, tail):
        """(first symbol, rest tokens, tail, read a fresh cell)"""
        if not t:
            if tail == 'B': return [(0, (), 'B', 0)]
            return [(0, (), tail, tail == 'F'), (1, (), tail, tail == 'F')]
        x, rest = t[0], t[1:]
        if x[0] == 's': return [(x[1], rest, tail, 0)]
        _, b, k = x
        lead = tuple(('s', y) for y in b[1:])
        hs = [(b[0], lead + (('r', b, (k - 1) % P),) + rest, tail, 0)]
        if (c - k) % P == 0:
            hs.append((b[0], lead + tuple(('s', y) for y in b * (c - 1)) + rest, tail, 0))
        return hs
    return norm, heads

def show_tok(x):
    if x[0] == 's': return str(x[1])
    return '(' + ''.join(map(str, x[1])) + ')^' + str(x[2])

def analyze(spec, Kmax, c, P, blocks, out=print, maxkeys=400000):
    T, m = table(spec)
    S_ = 'ABCDEFGH'
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
    R, base = tail_set(T, lent)
    if R is None: return 'V fails: ' + base
    if not acyclic(T, lent, rent): return 'V fails: visit cell process has a cycle'
    if not acyclic(T, rent, rent): return 'W fails: walk cell process has a cycle'
    norm, heads = make(Kmax, c, P, blocks)
    S = {}; deps = {}; work = []
    def get(key, reader):
        if key not in S:
            if len(S) >= maxkeys: raise OverflowError
            q, t, tail = key
            S[key] = {(o, 0) for o in base[q]} if t == () else set()
            deps[key] = set(); work.append(key)
        if reader is not None: deps[key].add(reader)
        return S[key]
    def proc(q, x, t, tail, fl, reader):
        """outcomes ((r, t', tail') or None or 'E', fresh flag)"""
        res = set(); todo = [(q, x, t, tail, fl)]; done = set()
        while todo:
            st = todo.pop()
            if st in done: continue
            done.add(st); q1, x1, t1, tl1, f1 = st
            a = T[(q1, x1)]
            if a is None: res.add((None, f1)); continue
            w, d, q2 = a
            if d == 'R':
                t2, tl2 = norm((('s', w),) + t1, tl1)
                res.add(((q2, t2, tl2), f1)); continue
            for o, f in list(get((q2, t1, tl1), reader)):
                if o is None or o == 'E': res.add((o, f | f1)); continue
                todo.append((o[0], w, o[1], o[2], f | f1))
        return res
    def evaluate(key):
        q, t, tail = key; new = set()
        for x, rest, tl, f in heads(t, tail): new |= proc(q, x, rest, tl, int(f), key)
        return new
    starts = [(q, (), 'F') for q in rent]
    try:
        while True:
            while work:
                key = work.pop()
                new = evaluate(key)
                if not new <= S[key]:
                    S[key] |= new
                    work.extend(deps[key])
            succ = {}; todo = list(starts); seen = set(starts)
            while todo:
                u = todo.pop()
                succ[u] = proc(u[0], 0, u[1], u[2], 0, None)
                nb = [(v, f) for v, f in succ[u]]
                if u[2] == 'F': nb.append(((u[0], u[1], 'B'), 0))   # the B companion
                for v, f in nb:
                    if v is None or v == 'E' or v in seen: continue
                    seen.add(v); todo.append(v)
            if not work: break
    except OverflowError:
        return 'too many keys'
    G = set(succ); changed = True
    while changed:
        changed = False
        for u in list(G):
            if any(v is None or v == 'E' or v not in G for v, f in succ[u]):
                G.discard(u); changed = True
    # cycles: tail U/B any edge; tail F only fresh-free edges
    color = {}; cyc = []
    sys.setrecursionlimit(100000)
    def edges(u):
        for v, f in succ[u]:
            if v is None or v == 'E' or v in G: continue
            if u[2] == 'F' and f: continue
            yield v
    def dfs(u):
        color[u] = 1
        for v in edges(u):
            if color.get(v) == 1: cyc.extend([v, u]); return False
            if v not in color and not dfs(v): cyc.append(u); return False
        color[u] = 2
        return True
    show = lambda u: S_[u[0]] + ':' + (' '.join(map(show_tok, u[1])) or '.') + '/' + u[2]
    if not all(dfs(s) for s in succ if s not in G and s not in color):
        out('  cycle: ' + ' <- '.join(show(x) for x in cyc[:8]))
        return 'fails at K=%d c=%d P=%d' % (Kmax, c, P)
    nF = sum(1 for u in succ if u[2] == 'F'); fresh_cyc = 0
    out('  %d visit keys, %d outcomes; walk graph %d nodes (%d with fresh tail), glider %d'
        % (len(S), sum(len(v) for v in S.values()), len(succ), nF, len(G)))
    out('  glider: ' + ' | '.join(sorted(show(u) for u in G)[:10]) + (' ...' if len(G) > 10 else ''))
    return 'pass'

if __name__ == '__main__':
    args = sys.argv[1:]
    K = 8; c = 3; P = 2; mir = False; blocks = ['0', '1', '10', '01']
    while args and args[0].startswith('-') and '_' not in args[0]:
        a = args.pop(0)
        if a.startswith('-K'): K = int(a[2:])
        elif a.startswith('-c'): c = int(a[2:])
        elif a.startswith('-P'): P = int(a[2:])
        elif a.startswith('-b'): blocks = a[2:].split(',')
        elif a == '--mirror': mir = True
    blocks = [tuple(int(ch) for ch in b) for b in blocks]
    for spec in args:
        print(spec, '(mirrored)' if mir else '', end=': ')
        print(analyze(mirror(spec) if mir else spec, K, c, P, blocks, out=lambda s: print('\n' + s, end='')))
