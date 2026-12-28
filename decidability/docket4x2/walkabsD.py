#!/usr/bin/env python3
"""walkabs.py with the unknown tail summarized by a state of an automaton read from the far end.

Notes: ../targets/4x2-walk-precision.md. Same argument as walkabs.py (V, W, A there). An
abstract left word is (p, s): an exact prefix p of at most K cells, then a tail u whose state
D(u) is s, where D reads u from its far end (D(x u) = delta(D(u), x), D(blank) = s0, and
delta(s0, 0) = s0 so trailing blanks do not matter). walkabs.py is D with one state. Splitting
the tail is exact: x u has state s iff u has a state s' with delta(s', x) = s. Truncating a
prefix past K cells folds the cells it drops into the state. Escapes (a visit on a blank tail)
are added only at keys whose tail state can be the blank one.

Automata (-D...): one = one state; blank = blank or not; and others below.
"""
import sys, functools
from walkabs import table, mirror, tail_set, acyclic

def automaton(name):
    """(states, s0, delta) with delta[(s, x)] = state of x u when u has state s"""
    if name == 'one':
        return [0], 0, {(0, 0): 0, (0, 1): 0}
    if name == 'blank':   # 0 = blank, 1 = not
        return [0, 1], 0, {(0, 0): 0, (0, 1): 1, (1, 0): 1, (1, 1): 1}
    if name.startswith('lead'):   # length of the leading 0-run, capped at c, and blank-or-not
        c = int(name[4:])
        # states: ('b',) blank; (k,) nonblank with k leading zeros (k capped at c)
        st = ['b'] + list(range(c + 1))
        d = {}
        for s in st:
            d[(s, 1)] = 0
            d[(s, 0)] = 'b' if s == 'b' else min(s + 1, c)
        return st, 'b', d
    if name.startswith('par'):    # parity of the leading 0-run (up to cap c) and blank-or-not
        c = int(name[3:])
        st = ['b'] + [k for k in range(c)] + [('p', 0), ('p', 1)]
        d = {}
        for s in st:
            d[(s, 1)] = 0
            if s == 'b': d[(s, 0)] = 'b'
            elif isinstance(s, int): d[(s, 0)] = s + 1 if s + 1 < c else ('p', (s + 1) % 2)
            else: d[(s, 0)] = ('p', 1 - s[1])
        return st, 'b', d
    raise ValueError(name)

def analyze(spec, K, Dname, out=print, maxkeys=300000):
    T, m = table(spec)
    S_ = 'ABCDEFGH'
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
    R, base = tail_set(T, lent)
    if R is None: return 'V fails: ' + base
    if not acyclic(T, lent, rent): return 'V fails: visit cell process has a cycle'
    if not acyclic(T, rent, rent): return 'W fails: walk cell process has a cycle'
    states, s0, delta = automaton(Dname)
    pred = {}
    for (s, x), t in delta.items(): pred.setdefault(t, []).append((x, s))
    def tr(p, s):
        while len(p) > K:
            s = delta[(s, p[-1])]; p = p[:-1]
        return p, s
    def heads(a):
        p, s = a
        if p: return [(p[0], (p[1:], s))]
        return [(x, ((), s2)) for x, s2 in pred.get(s, [])]
    S = {}; deps = {}; work = []
    def get(key, reader):
        if key not in S:
            if len(S) >= maxkeys: raise OverflowError
            q, (p, s) = key
            S[key] = set(base[q]) if (p == () and s == s0) else set()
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
            if d == 'R': res.add((q2, tr((w,) + r1[0], r1[1]))); continue
            for o in list(get((q2, r1), reader)):
                if o is None or o == 'E': res.add(o); continue
                todo.append((o[0], w, o[1]))
        return res
    def evaluate(key):
        q, a = key; new = set()
        for x, rest in heads(a): new |= proc(q, x, rest, key)
        return new
    # every left word: (empty prefix, any state)
    starts = [(q, ((), s)) for q in rent for s in states]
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
    show = lambda u: S_[u[0]] + ':' + ''.join(map(str, u[1][0])) + '/' + str(u[1][1])
    if not all(dfs(s) for s in starts if s not in G):
        out('  cycle: ' + ' <- '.join(show(x) for x in cyc[:8]))
        return 'A fails at K=%d D=%s' % (K, Dname)
    @functools.lru_cache(None)
    def depth(u):
        if u in G: return 0
        return 1 + max([depth(v) for v in succ[u] if v is not None and v != 'E'] + [0])
    out('  %d visit keys, %d outcomes; walk graph %d nodes, glider %d nodes, at most %d steps to it'
        % (len(S), sum(len(v) for v in S.values()), len(succ), len(G), max(depth(s) for s in starts)))
    return 'pass'

if __name__ == '__main__':
    args = sys.argv[1:]
    K = 11; mir = False; D = 'blank'
    while args and args[0].startswith('-') and '_' not in args[0]:
        a = args.pop(0)
        if a.startswith('-K'): K = int(a[2:])
        elif a.startswith('-D'): D = a[2:]
        elif a == '--mirror': mir = True
    for spec in args:
        print(spec, '(mirrored)' if mir else '', end=': ')
        print(analyze(mirror(spec) if mir else spec, K, D, out=lambda s: print('\n' + s, end='')))
