# Zigzag 6 (---0LB_1LC1RD_1LA1LC_1RB0RB), notes ../targets/4x2-zigzag6.md.
# Abstract left-visit semantics on words (known prefix of length <= K) + unknown tail, least fixpoint
import itertools, sys
K = int(sys.argv[1]) if len(sys.argv) > 1 else 6
def trunc(p): return p[:K]
WORDS = [p for n in range(K + 1) for p in itertools.product((0, 1), repeat=n)]
# outcome: None (halt) or (exit, prefix)
S = {(q, p): set() for q in 'ABC' for p in WORDS}
def get(q, p): return S[(q, trunc(p))]
def heads(p):
    if p: return [(p[0], p[1:])]
    return [(0, ()), (1, ())]
def step(q, p):
    out = set()
    for x, rest in heads(p):
        if q == 'A':
            if x == 0: out.add(None); continue
            for r in get('B', rest):
                if r is None: out.add(None); continue
                s, v = r
                if s == 'D': out.add(('B', trunc((1,) + v))); continue
                for r2 in get('C', v):
                    if r2 is None: out.add(None); continue
                    s2, v2 = r2
                    out.add(('B', trunc((0,) + v2)) if s2 == 'D' else ('D', trunc((1,) + v2)))
        elif q == 'B':
            if x == 1: out.add(('D', trunc((1,) + rest))); continue
            for r in get('C', rest):
                if r is None: out.add(None); continue
                s, v = r
                out.add(('B', trunc((0,) + v)) if s == 'D' else ('D', trunc((1,) + v)))
        else:
            for r in get('A' if x == 0 else 'C', rest):
                if r is None: out.add(None); continue
                s, v = r
                out.add(('B', trunc((0,) + v)) if s == 'D' else ('D', trunc((1,) + v)))
    return out
changed = True; it = 0
while changed:
    changed = False; it += 1
    for key in S:
        new = step(*key)
        if not new <= S[key]:
            S[key] |= new; changed = True
print('fixpoint after', it, 'rounds; outcomes', sum(len(v) for v in S.values()))
def Phi(p):
    res = set()
    for r in get('C', p):
        if r is None: continue
        s, v = r
        res.add(trunc((0,) + v) if s == 'D' else trunc((1, 1) + v))
    return res
# graph of Phi on abstract words, from () ; glider = prefix 0 1 1 (needs K >= 3)
start = ()
seen = {start}; stack = [start]; edges = {}
while stack:
    p = stack.pop()
    if p[:3] == (0, 1, 1): edges[p] = set(); continue
    edges[p] = Phi(p)
    for y in edges[p]:
        if y not in seen: seen.add(y); stack.append(y)
# cycle among non-glider nodes?
color = {}
def dfs(u, path):
    color[u] = 1
    for v in edges[u]:
        if v[:3] == (0, 1, 1): continue
        if color.get(v) == 1:
            print('cycle through', ''.join(map(str, v))); return True
        if v not in color and dfs(v, path + [v]): return True
    color[u] = 2
    return False
cyc = dfs(start, [start])
# longest path to resolution
import functools
@functools.lru_cache(None)
def depth(u):
    if u[:3] == (0, 1, 1): return 0
    return 1 + max([depth(v) for v in edges[u]] + [0])
print('nodes', len(seen), 'cycle' if cyc else 'no cycle', 'max Phi steps', depth(start) if not cyc else '-')
