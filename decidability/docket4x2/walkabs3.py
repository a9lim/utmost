#!/usr/bin/env python3
"""walkabs.py with runs of short blocks as tokens (prototype, not Lean).

Notes: ../targets/4x2-walk-precision.md. Same argument as walkabs.py (V, W, A there). The
abstract left word is a sequence of at most K tokens followed by an unknown tail. A token is
a symbol, or a run b^n of a block b from a fixed list with n >= c and n = k (mod P). A run
of any length is one token, so a visit that reads through it and rewrites it (0^n into
(10)^n, say) leaves one token, and the rest of the word below is kept. Words are normalized
(adjacent runs of a block merged, a block next to its run absorbed, c explicit copies made a
run), which only enlarges the set a word stands for, as truncation to K tokens does. A visit
that enters a run reads its first cell and leaves the rest of the block, then b^(n-1): a run
again (n - 1 >= c) or c - 1 explicit copies. walkabs2.py is the case of the one block 0, P 2.
The least fixpoint is computed on demand, from the walk's start.
"""
import sys, functools
from walkabs import table, mirror, tail_set, acyclic

def make(K, c, P, blocks):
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
            L = len(b) * c
            bb = b * c
            if len(out) >= L and all(out[len(out) - L + h] == ('s', bb[h]) for h in range(L)):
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

TOK = {}
STATS = False
def show_tok(x):
    if x[0] == 's': return str(x[1])
    return '(' + ''.join(map(str, x[1])) + ')^' + str(x[2])

def analyze(spec, K, c, P, blocks, out=print, maxkeys=200000):
    T, m = table(spec)
    S_ = 'ABCDEFGH'
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
    R, base = tail_set(T, lent)
    if R is None: return 'V fails: ' + base
    if not acyclic(T, lent, rent): return 'V fails: visit cell process has a cycle'
    if not acyclic(T, rent, rent): return 'W fails: walk cell process has a cycle'
    norm, heads = make(K, c, P, blocks)
    S = {}; deps = {}; work = []
    def get(key, reader):
        if key not in S:
            if len(S) >= maxkeys: raise OverflowError
            S[key] = set(base[key[0]]) if key[1] == () else set()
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
            if d == 'R': res.add((q2, norm((('s', w),) + r1))); continue
            for o in list(get((q2, norm(r1)), reader)):
                if o is None or o == 'E': res.add(o); continue
                todo.append((o[0], w, o[1]))
        return res
    def evaluate(key):
        q, p = key; new = set()
        for x, rest in heads(p): new |= proc(q, x, rest, key)
        return new
    starts = [(q, ()) for q in rent]
    try:
        while True:
            while work:
                key = work.pop()
                if len(S) % 20000 == 0 and len(S) > 0 and STATS: print('keys', len(S), file=sys.stderr)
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
    except OverflowError:
        return 'too many keys'
    G = set(succ); changed = True
    while changed:
        changed = False
        for u in list(G):
            if any(v is None or v == 'E' or v not in G for v in succ[u]):
                G.discard(u); changed = True
    color = {}; cyc = []
    sys.setrecursionlimit(100000)
    def dfs(u):
        color[u] = 1
        for v in succ[u]:
            if v is None or v == 'E' or v in G: continue
            if color.get(v) == 1: cyc.extend([v, u]); return False
            if v not in color and not dfs(v): cyc.append(u); return False
        color[u] = 2
        return True
    show = lambda u: S_[u[0]] + ':' + (' '.join(map(show_tok, u[1])) or '.')
    if not all(dfs(s) for s in starts if s not in G):
        out('  cycle: ' + ' <- '.join(show(x) for x in cyc[:8]))
        return 'A fails at K=%d c=%d P=%d' % (K, c, P)
    @functools.lru_cache(None)
    def depth(u):
        if u in G: return 0
        return 1 + max([depth(v) for v in succ[u] if v is not None and v != 'E'] + [0])
    out('  %d visit keys, %d outcomes; walk graph %d nodes, glider %d nodes, at most %d steps to it'
        % (len(S), sum(len(v) for v in S.values()), len(succ), len(G), max(depth(s) for s in starts)))
    out('  glider: ' + ' | '.join(sorted(show(u) for u in G)[:12]) + (' ...' if len(G) > 12 else ''))
    return 'pass'

if __name__ == '__main__':
    args = sys.argv[1:]
    K = 8; c = 3; P = 2; mir = False; blocks = ['0', '10', '01']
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
