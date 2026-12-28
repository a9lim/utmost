#!/usr/bin/env python3
"""walkabs.py with the cell processes' acyclicity read through the table (prototype, not Lean).

Notes: ../targets/4x2-remaining.md. walkabs.py checks that a cell process has no cycle
assuming a sub-visit can come back in any right-entered state. Here the cell process is a
graph on (state, symbol, K-prefix of the word below): from (q, x, p) with q moving left
from x, writing w, into q2, an edge goes to (r, w, p') for every outcome (r, p') that the
table holds for the key (q2, p). The table is the least fixpoint of walkabs.py, so it holds
every way a real visit comes back (partial correctness: a visit that comes back has a
finite derivation). A real cell process maps to a path in the graph, so with no cycle
among the nodes reachable from full-length prefixes, every cell process is finite, and
V and W go through as in walkabs.py.

python3 walkref.py [-K7] [--mirror] SPEC...
python3 walkref.py --sweep FILE [K..] [--tc] > out.tsv   both sides of every machine; --tc takes
                                                         translated cyclers as escapes
"""
import sys, itertools, functools
from walkabs import table, mirror, tail_set, left_forever

def tc_tail_set(T, lent, W=8, cap=64, steps=5000, found=None):
    """tail_set of walkabs.py, with translated cyclers as escapes: a visit on a tail that
    reaches a fresh blank (everything deeper blank, never visited) in a state with W cells
    behind it, and later another fresh blank in the same state with the same W cells
    behind it, the head never more than W cells behind the first in between, runs on for
    ever in that cycle. found (a dict) collects each cycler as Walk.Cert's tcs wants it:
    (state, the W cells behind the head nearest first) -> steps of one round."""
    R = {(): None}; todo = [()]; base = {q: set() for q in lent}
    def strip(t):
        t = list(t)
        while t and t[-1] == 0: t.pop()
        return tuple(t)
    while todo:
        u = todo.pop()
        for q0 in lent:
            tape = list(u) + [0] * 4; pos = 0; q = q0; r = None
            maxpos = len(u) - 1; events = {}; minsince = {}
            for i in range(steps):
                if pos >= len(tape): tape += [0] * 16
                if pos > maxpos:
                    maxpos = pos
                    if left_forever(T, q): r = 'E'; break
                    if pos >= W:
                        key = (q, tuple(tape[pos - W:pos]))
                        hit = next((P1 for P1 in events.get(key, []) if minsince[P1][0] >= P1 - W), None)
                        if hit is not None:
                            if found is not None:
                                found[(q, tuple(reversed(key[1])))] = i - minsince[hit][1]
                            r = 'E'; break
                        events.setdefault(key, []).append(pos); minsince[pos] = [pos, i]
                a = T[(q, tape[pos])]
                if a is None: r = 'H'; break
                tape[pos] = a[0]; pos += 1 if a[1] == 'L' else -1; q = a[2]
                for P1 in minsince:
                    if pos < minsince[P1][0]: minsince[P1][0] = pos
                if pos < 0: r = 'R'; break
            if r is None: return None, 'a visit on a tail does not end'
            if r == 'R':
                v = strip(tape)
                if v not in R:
                    if len(R) >= cap: return None, 'more than %d tails' % cap
                    R[v] = None; todo.append(v)
            elif u == ():
                base[q0].add(None if r == 'H' else 'E')
    return R, base

def lfp(T, lent, base, K):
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
    # worklist over keys, with readers
    deps = {k: set() for k in S}
    def evaluate(key, record):
        q, p = key; new = set()
        for x, rest in heads(p):
            res = set(); todo = [(q, x, rest)]; done = set()
            while todo:
                st = todo.pop()
                if st in done: continue
                done.add(st); q1, x1, r1 = st
                a = T[(q1, x1)]
                if a is None: res.add(None); continue
                w, d, q2 = a
                if d == 'R': res.add((q2, tr((w,) + r1))); continue
                k2 = (q2, tr(r1))
                if record: deps[k2].add(key)
                for o in S[k2]:
                    if o is None or o == 'E': res.add(o); continue
                    todo.append((o[0], w, o[1]))
            new |= res
        return new
    work = list(S)
    inwork = set(work)
    while work:
        key = work.pop(); inwork.discard(key)
        new = evaluate(key, True)
        if not new <= S[key]:
            S[key] |= new
            for k in deps[key]:
                if k not in inwork: work.append(k); inwork.add(k)
    return S, proc

def ranked(T, S, K, entry):
    """the rank of every node reachable from (q, x, p), q in entry, |p| = K, or None on a cycle"""
    rank = {}; onstack = set()
    def succ(u):
        q, x, p = u
        a = T[(q, x)]
        if a is None or a[1] == 'R': return []
        w, _, q2 = a
        return [(o[0], w, o[1]) for o in S[(q2, p)] if o is not None and o != 'E']
    for q in entry:
        for x in (0, 1):
            for p in itertools.product((0, 1), repeat=K):
                u0 = (q, x, p)
                if u0 in rank: continue
                stack = [(u0, iter(succ(u0)))]; onstack.add(u0)
                while stack:
                    u, it = stack[-1]
                    v = next(it, None)
                    if v is None:
                        stack.pop(); onstack.discard(u)
                        rank[u] = 1 + max([rank[s] for s in succ(u)] + [-1])
                        continue
                    if v in onstack: return None
                    if v not in rank:
                        stack.append((v, iter(succ(v)))); onstack.add(v)
    return rank

def analyze(spec, K, out=print, tails=None):
    T, m = table(spec)
    S_ = 'ABCDEFGH'
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
    R, base = tail_set(T, lent) if tails is None else tails(T, lent)
    if R is None: return 'V fails: ' + base
    S, proc = lfp(T, lent, base, K)
    rk = ranked(T, S, K, lent)
    if rk is None: return 'V fails: visit cell graph has a cycle at K=%d' % K
    rk2 = ranked(T, S, K, rent)
    if rk2 is None: return 'W fails: walk cell graph has a cycle at K=%d' % K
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
    color = {}
    def dfs(u):
        color[u] = 1
        for v in succ[u]:
            if v is None or v == 'E' or v in G: continue
            if color.get(v) == 1 or (v not in color and not dfs(v)): return False
        color[u] = 2
        return True
    sys.setrecursionlimit(100000)
    if not all(dfs(s) for s in starts if s not in G): return 'A fails at K=%d: a cycle outside the glider' % K
    out('  %d tails, max rank %d; walk graph %d nodes, glider %d nodes'
        % (len(R), max(list(rk.values()) + list(rk2.values()) + [0]), len(succ), len(G)))
    return 'pass'

def best(spec, Ks=(7, 11), tails=None):
    r = None
    for K in Ks:
        r = analyze(spec, K, out=lambda s: None, tails=tails)
        if r == 'pass' or 'tails' in r or 'does not end' in r: return r, K
    return r, K

if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--sweep':
        # --sweep FILE [K..] [--tc]: --tc takes translated cyclers (window 8) as escapes
        import time
        tails = None
        if '--tc' in args: args.remove('--tc'); tails = tc_tail_set
        Ks = tuple(int(k) for k in args[2:]) or (7, 11)
        for line in open(args[1]):
            spec = line.split()[0]
            if spec == 'machine' or '_' not in spec: continue
            t = time.time()
            rl, kl = best(spec, Ks, tails); rr, kr = best(mirror(spec), Ks, tails)
            print('%s\t%s\t%s\t%.2f' % (spec, rl if rl != 'pass' else 'pass K=%d' % kl,
                                        rr if rr != 'pass' else 'pass K=%d' % kr, time.time() - t), flush=True)
        sys.exit()
    K = 7; mir = False
    while args and (args[0].startswith('-K') or args[0] == '--mirror'):
        a = args.pop(0)
        if a.startswith('-K'): K = int(a[2:])
        else: mir = True
    for spec in args:
        print(spec, '(mirrored)' if mir else '', end=': ')
        print(analyze(mirror(spec) if mir else spec, K, out=lambda s: print('\n' + s, end='')))
