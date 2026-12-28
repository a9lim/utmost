#!/usr/bin/env python3
# Notes: ../targets/4x2-zigzag4.md section 7. Usage: regionterm.py SPEC L|R K...
"""Do visits of SPEC to the SIDE end? Mirror view: the visit is a walk the other way inside a
region whose far end is an exit (stepping off it ends the visit). Visits back into the region
end by length induction (exit boundary, acyclic cell process). The walk over fresh cells is a
map on region words; abstract by K-prefix (rest: some word, then the exit). Termination follows
if the abstract map has no infinite path (no cycle) from every arrival."""
import sys, itertools, functools
sys.path.insert(0, '/Users/a9lim/Work/utmost/decidability/docket4x2')
from walkabs import table, mirror, acyclic
def check(spec, K):
    T, m = table(spec)        # here: visits to the LEFT are the region visits; walk to the right
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
    if not acyclic(T, lent, rent): return 'region visit cell process has a cycle'
    if not acyclic(T, rent, rent): return 'walk cell process has a cycle'
    tr = lambda p: p[:K]
    WORDS = [p for n in range(K + 1) for p in itertools.product((0, 1), repeat=n)]
    S = {(q, p): set() for q in lent for p in WORDS}
    for q in lent: S[(q, ())].add('X')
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
                if o is None or o == 'X': res.add(o); continue
                todo.append((o[0], w, o[1]))
        return res
    ch = True
    while ch:
        ch = False
        for (q, p) in S:
            new = set()
            for x, rest in heads(p): new |= proc(q, x, rest)
            if not new <= S[(q, p)]: S[(q, p)] |= new; ch = True
    starts = [(q, ()) for q in rent]
    succ = {}; todo = list(starts); seen = set(starts)
    while todo:
        u = todo.pop(); succ[u] = proc(u[0], 0, u[1])
        for v in succ[u]:
            if v is None or v == 'X' or v in seen: continue
            seen.add(v); todo.append(v)
    color = {}; cyc = []
    def dfs(u):
        color[u] = 1
        for v in succ[u]:
            if v is None or v == 'X': continue
            if color.get(v) == 1: cyc.append(v); return False
            if v not in color and not dfs(v): return False
        color[u] = 2
        return True
    sys.setrecursionlimit(100000)
    if not all(dfs(s) for s in starts):
        return 'cycle at K=%d through %s' % (K, 'ABCD'[cyc[0][0]] + ':' + ''.join(map(str, cyc[0][1])))
    @functools.lru_cache(None)
    def depth(u): return 1 + max([depth(v) for v in succ[u] if v is not None and v != 'X'] + [0])
    return 'visits end: walk graph %d nodes, at most %d steps' % (len(succ), max(depth(s) for s in starts))
if __name__ == '__main__':
    spec, side = sys.argv[1], sys.argv[2]
    # visits of spec to the left = walk to the left with region visits to the right = mirror(spec) walking right
    sp = mirror(spec) if side == 'L' else spec
    for K in map(int, sys.argv[3:]): print(spec, 'visits to the', side, 'K=%d:' % K, check(sp, K))
