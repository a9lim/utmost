#!/usr/bin/env python3
"""The walk over blanks with exact prefixes, the K-prefix table only for fresh cells (prototype).

Notes: ../targets/4x2-walk-precision.md. V and W as in walkabs.py. Over blanks, a walk node
is a state and an exact left prefix p, with the rest of the word not yet read (fresh). A step
runs the cell process on the known cells exactly; a visit that steps past them into fresh
cells takes its outcomes from walkabs.py's K-prefix table at the empty key, whose come-backs
make the first <= K fresh cells known (beyond them, fresh again: this is where it can lose).
Prefixes only grow, so the walk tree has no cycles; it passes if every branch reaches a halt,
an escape or the K-prefix glider within a depth cap.
"""
import sys, itertools, functools
from walkabs import table, mirror, tail_set, acyclic

def ktable(T, lent, rent, base, K):
    tr = lambda p: p[:K]
    WORDS = [p for n in range(K + 1) for p in itertools.product((0, 1), repeat=n)]
    S = {(q, p): set() for q in lent for p in WORDS}
    for q in lent: S[(q, ())] |= base[q]
    heads = lambda p: [(p[0], p[1:])] if p else [(0, ()), (1, ())]
    def proc(q, x, rest):
        res = set(); todo = [(q, x, rest)]; done = set()
        while todo:
            st = todo.pop()
            if st in done: continue
            done.add(st); q1, x1, r1 = st
            a = T[(q1, x1)]
            if a is None: res.add(None); continue
            w, d, q2 = a
            if d == 'R': res.add((q2, tr((w,) + r1))); continue
            for o in S[(q2, tr(r1))]:
                if o is None or o == 'E': res.add(o); continue
                todo.append((o[0], w, o[1]))
        return res
    changed = True
    while changed:
        changed = False
        for (q, p) in S:
            new = set()
            for x, rest in heads(p): new |= proc(q, x, rest)
            if not new <= S[(q, p)]: S[(q, p)] |= new; changed = True
    starts = [(q, ()) for q in rent]
    succ = {}; todo = list(starts); seen = set(starts)
    while todo:
        u = todo.pop()
        succ[u] = proc(u[0], 0, u[1])
        for v in succ[u]:
            if v is None or v == 'E' or v in seen: continue
            seen.add(v); todo.append(v)
    G = set(succ); changed = True
    while changed:
        changed = False
        for u in list(G):
            if any(v is None or v == 'E' or v not in G for v in succ[u]):
                G.discard(u); changed = True
    return S, G

def analyze(spec, K, cap=40, maxnodes=200000, out=print):
    T, m = table(spec)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
    R, base = tail_set(T, lent)
    if R is None: return 'V fails: ' + base
    if not acyclic(T, lent, rent): return 'V fails: visit cell process has a cycle'
    if not acyclic(T, rent, rent): return 'W fails: walk cell process has a cycle'
    S, G = ktable(T, lent, rent, base, K)
    @functools.lru_cache(None)
    def visit(q, cells):
        if not cells: return frozenset(S[(q, ())])
        return frozenset(proc(q, cells[0], cells[1:]))
    def proc(q, x, rest):
        res = set(); todo = [(q, x, rest)]; done = set()
        while todo:
            st = todo.pop()
            if st in done: continue
            done.add(st); q1, x1, r1 = st
            a = T[(q1, x1)]
            if a is None: res.add(None); continue
            w, d, q2 = a
            if d == 'R': res.add((q2, (w,) + r1)); continue
            for o in visit(q2, r1):
                if o is None or o == 'E': res.add(o); continue
                todo.append((o[0], w, o[1]))
        return res
    def inG(u):
        q, p = u
        return (q, p[:K]) in G
    level = {(q, ()) for q in rent if (q, ()) not in G}
    nodes = 0; depth = 0
    while level:
        depth += 1
        if depth > cap: return 'fails: a branch longer than %d steps' % cap
        nxt = set()
        for u in level:
            for v in proc(u[0], 0, u[1]):
                if v is None or v == 'E' or inG(v): continue
                nxt.add(v)
        nodes += len(nxt)
        if nodes > maxnodes: return 'fails: more than %d walk nodes' % maxnodes
        level = nxt
    out('  %d walk nodes, depth %d, %d visit keys, glider %d' % (nodes, depth, visit.cache_info().currsize, len(G)))
    return 'pass'

if __name__ == '__main__':
    args = sys.argv[1:]
    K = 11; mir = False; cap = 40
    while args and args[0].startswith('-') and '_' not in args[0]:
        a = args.pop(0)
        if a.startswith('-K'): K = int(a[2:])
        elif a.startswith('-d'): cap = int(a[2:])
        elif a == '--mirror': mir = True
    for spec in args:
        print(spec, '(mirrored)' if mir else '', end=': ')
        print(analyze(mirror(spec) if mir else spec, K, cap, out=lambda s: print('\n' + s, end='')))
