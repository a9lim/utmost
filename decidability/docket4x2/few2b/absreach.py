"""Abstract forward reachability over side automata (halting allowed).
Automaton: (k, d) with d[(a,x)] -> a', reading a half-tape from the far end, state 0 = blank start, d[(0,0)] = 0.
Class (a, q, s, b). Successors as in Mitm.check (preimages on the side the head moves into)."""
import sys
from collections import deque
M15 = '---0LB_0LC1LC_1RD0LA_1RC0RD'
def parse(m):
    tm = {}
    for q, p in enumerate(m.split('_')):
        for x in range(2):
            t = p[3*x:3*x+3]
            tm[q, x] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm
class Auto:
    def __init__(self, states, d, label=None):
        # states: list of hashable; states[0] is start; d: dict (state, x) -> state
        self.states = states; self.idx = {s:i for i,s in enumerate(states)}
        self.d = [[self.idx[d[(s,x)]] for x in (0,1)] for s in states]
        self.pre = [[[] for x in (0,1)] for s in states]
        for i in range(len(states)):
            for x in (0,1):
                self.pre[self.d[i][x]][x].append(i)
        assert self.d[0][0] == 0
    def cls(self, word_far_first):
        a = 0
        for x in word_far_first: a = self.d[a][x]
        return a
def build(start, step):
    """BFS-build automaton from start state and step(s, x) -> s'"""
    states = [start]; seen = {start}; d = {}
    i = 0
    while i < len(states):
        s = states[i]; i += 1
        for x in (0,1):
            t = step(s, x); d[(s,x)] = t
            if t not in seen: seen.add(t); states.append(t)
    return Auto(states, d)
def runside(spec):
    KP = {}
    for part in spec.split(','):
        sym, kp = part.split('='); k, p = kp.split('.'); KP[int(sym)] = (int(k), int(p))
    def nxt(c, sym):
        K, P = KP[sym]
        if isinstance(c, int): return c+1 if c < K else ('t', 0)
        return ('t', (c[1]+1) % P)
    first = lambda sym: 1 if KP[sym][0] >= 1 else ('t', 0)
    def step(s, x):
        if s is None: return None if x == 0 else (1, first(1))
        sym, c = s
        return (sym, nxt(c, sym)) if x == sym else (x, first(x))
    return step, None
def window(W):
    def step(s, x): return (s + (x,))[-W:] if (s or x) else s
    return step, ()
def prefix(P):
    # exact first P cells from the far end (after leading blanks), then frozen
    def step(s, x):
        if s == () and x == 0: return ()
        if len(s) >= P: return s if s[-1:] == ('F',) else s[:P] + ('F',) if False else s
        return s + (x,)
    return step, ()
def product(*parts):
    steps = [p[0] for p in parts]; starts = tuple(p[1] for p in parts)
    def step(s, x): return tuple(st(si, x) for st, si in zip(steps, s))
    return build(starts, step)
def reach(tm, L, R, starts, forbid=None, stopset=None, limit=10**8):
    seen = set(starts); dq = deque(starts); par = {s: None for s in starts}
    hits = []
    while dq:
        c = dq.popleft()
        if forbid and forbid(c): hits.append(c); continue
        if stopset and stopset(c): continue
        a, q, s, b = c
        tr = tm[q, s]
        if tr is None: continue
        w, dd, q2 = tr
        if dd == 1:
            a2 = L.d[a][w]
            succ = [(a2, q2, x, b2) for x in (0,1) for b2 in R.pre[b][x]]
        else:
            b2 = R.d[b][w]
            succ = [(a2, q2, x, b2) for x in (0,1) for a2 in L.pre[a][x]]
        for c2 in succ:
            if c2 not in seen:
                seen.add(c2); par[c2] = c; dq.append(c2)
                if len(seen) > limit: raise Exception('limit')
    return seen, hits, par
