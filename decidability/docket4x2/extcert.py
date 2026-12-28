#!/usr/bin/env python3
"""The extent family (lean/Utmost/Extent.lean): analysis and certificates.

Notes: ../targets/4x2-extent.md. This is gtli.py (../targets/4x2-remaining.md section 5)
recomputed with exactly the definitions the kernel checks, so that a machine passes here if
and only if its certificate passes `Extent.check`:

  classes a reverse DFA reads a word from its far end: class(x :: u) = dfa[class(u)][x], the
          blank word alone in class 0. R, a set of classes with 0, closed under tails and
          visits, holds the tails. DFA2 (blank or not) with R every class is gtli.py's `$`/`+`.
  words   an abstract word is (p, l): l = 0, the word is p up to blanks; l > 0, p is a prefix
          and the cells past it a word of class l. ext is one past the last nonblank.
  table   keys (q, a), q entered by a move to the left; outcomes None (halt) or (r, a', g):
          the visit comes back in r leaving a word a' describes, and if g < cap its extent is
          at most the old extent plus g. Escapes are left out. Blank keys hold the simulated
          visits on the blank word; the others are closed under the cell process.
  V'      visits on tails end, by induction on (stratum, ext(word) * B + pot(q, full word)):
          for every full key k of a nonblank tail and every sub-visit (q2, a, G) of its cell
          process (G the growth so far), a describes tails, and every full refinement f of a
          that is not blank is in a lower stratum, or in the same one with
          pot f + G * B < pot k + B (G < cap), or f exact and
          ext f * B + pot f < lo k * B + pot k (lo k: the least extent a word with key k has).
          Strata (strata=True) are the components of the call graph, ranked so that only the
          edges with no bound need a lower one. With weights and vw, the measure weighs the
          word first (muW): a sub-visit in the same stratum is on a word at least one lighter,
          or on one no heavier that meets the bounds above. Visits on other words end by
          induction on the cells before the longest tail at the end of the word, which no
          visit adds to.
  W, A    the walk over blanks on abstract words (glider, nodes with depths), from ([], l)
          for every class l in every state a move to the right enters.

Classes come from the visits on sampled tails (learn_dfa, RPNI-style) or are k-testable
(ktest_dfa); `search` tries $/+ first, then those.

python3 extcert.py [-K7] [--mirror] SPEC...       verdicts ($/+, no strata)
python3 extcert.py --sweep FILE [K..] > out.tsv   both sides of every machine in FILE, $/+
python3 extcert.py --search FILE [PROCS] > out    both sides, every candidate, with strata
python3 extcert.py --emit FILE LEANROOT [BUDGET]  Lean modules Generated/Extent/Part<i>.lean
python3 extcert.py --test FILE|'SPEC SIDE K [DFA R]'..   a scratch module on stdout
"""
import sys, itertools
from walkabs import table, mirror, left_forever

CAP = 4
STEPS = 5000
WIN = 8


class Fail(Exception):
    pass


def ext(p):
    k = len(p)
    while k and p[k - 1] == 0:
        k -= 1
    return k


# The class of the cells past a prefix is read by a reverse DFA: class 0 is the blank word,
# class(x :: u) = dfa[class(u)][x]. The default has two classes, blank and nonblank: the
# `$` and `+` of gtli.py.
DFA2 = ((0, 1), (1, 1))


CLIP = 20   # weight bounds above this are no bound; below its negative, raised to it


def dadd(a, b):
    if a is None or b is None: return None
    s = a + b
    return None if s > CLIP else max(s, -CLIP)


def dmax(a, b):
    return None if a is None or b is None else max(a, b)


def weights(kind, dfa):
    """wt[l][x]: what a cell x weighs on top of a word of class l (nothing for a blank on the
    blank word): the 1s, the 0s inside the support, the extent, or a * 1s + b * 0s"""
    d = len(dfa)
    if kind == 'ones': kind = (1, 0)
    elif kind == 'zeros': kind = (0, 1)
    elif kind == 'ext': kind = (1, 1)
    if isinstance(kind, tuple) and len(kind) == 2 and all(isinstance(v, int) for v in kind):
        a, b = kind
        return tuple((0 if l == 0 else b, a) for l in range(d))
    return tuple(tuple(r) for r in kind)


def dfa_ok(dfa):
    """class 0 is reached exactly from class 0 by a blank"""
    return all((dfa[l][x] == 0) == (l == 0 and x == 0) for l in range(len(dfa)) for x in range(len(dfa[0])))


class Machine:
    def __init__(self, spec, K, cap=CAP, n=2, dfa=DFA2, R=None, strata=False, wt=None, vw=False, sim=0):
        self.spec, self.K, self.cap, self.n, self.strata = spec, K, cap, n, strata
        # visits on the words of extent at most sim are simulated, like the blank word's
        self.sim = sim
        # with vw the measure of visits on tails weighs the word first (needs weights)
        assert not vw or wt is not None
        self.vw = vw
        # with weights, every outcome carries a bound on the weight past its prefix (self.D) and
        # the walk is ranked: its cycles outside the glider must lose weight every round
        self.ranked = wt is not None
        self.wt = weights(wt if wt is not None else (0, 0), dfa)
        assert dfa_ok(dfa), dfa
        self.dfa, self.d = dfa, len(dfa)
        # the tails: classes closed under taking the tail, holding the blank word
        self.R = set(range(self.d)) if R is None else set(R)
        assert 0 in self.R and all(l in self.R for l in range(self.d) for y in range(n)
                                   if dfa[l][y] in self.R), (dfa, R)
        self.T, self.m = table(spec)
        T = self.T
        self.lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
        self.rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
        self.S = {}       # key -> set of outcomes
        self.D = {}       # (key, outcome) -> the most the weight past the prefix grows (None: no bound)
        self.deps = {}    # key -> keys whose evaluation read it
        self.work = []

    # ---- words ----
    def clsfrom(self, v, l):
        """the class of v followed by a word of class l"""
        for x in reversed(v):
            l = self.dfa[l][x]
        return l

    def full(self, L):
        k = ext(L)
        return (tuple(L[:k]), 0) if k <= self.K else (tuple(L[:self.K]), self.clsfrom(L[self.K:], 0))

    def cons(self, w, a):
        p, l = a
        if l == 0:
            return self.full((w,) + p)
        q = (w,) + p
        return (q[:self.K], self.clsfrom(q[self.K:], l))

    def heads(self, a):
        p, l = a
        if p:
            return [(p[0], (p[1:], l))]
        return [(x, ((), l2)) for l2 in range(self.d) for x in range(self.n) if self.dfa[l2][x] == l]

    def rtype(self, a):
        """the words a describes are tails"""
        return self.clsfrom(a[0], a[1]) in self.R

    @staticmethod
    def isblank(a):
        return a[1] == 0 and ext(a[0]) == 0

    def issim(self, a):
        """a describes one word, of extent at most sim: its visits are simulated (Lean's isSimA)"""
        return a[1] == 0 and ext(a[0]) <= self.sim

    def describes(self, a, L):
        """L is a word a describes (Lean's ma)"""
        p, l = a
        if l == 0:
            return ext(p) == ext(L) and tuple(p[:ext(p)]) == tuple(L[:ext(L)])
        Lp = tuple(L) + (0,) * max(0, len(p) - len(L))
        return Lp[:len(p)] == tuple(p) and self.clsfrom(Lp[len(p):], 0) == l

    def refine(self, a):
        p, l = a
        if l == 0:
            return [self.full(p)]
        if len(p) >= self.K:
            return [(p[:self.K], self.clsfrom(p[self.K:], l))]
        return self.allref(self.K - len(p), p, l)

    def allref(self, d, p, l):
        """the full keys of the words p u, u of class l, d cells short of K"""
        if d == 0:
            return [(p, l)]
        out = []
        for y in range(self.n):
            for l2 in range(self.d):
                if self.dfa[l2][y] == l:
                    if l2 == 0: out.append((p + (y,), 0))
                    else: out += self.allref(d - 1, p + (y,), l2)
        return out

    @staticmethod
    def lo(a):
        return len(a[0]) + 1 if a[1] else ext(a[0])

    def gadd(self, a, b):
        return min(self.cap, a + b)

    # ---- the blank word ----
    def blank_visits(self):
        """the visit from each left-entered q on the blank word, simulated with translated
        cyclers (window WIN) as escapes: H, E, or (r, word); and the cyclers found"""
        T = self.T
        base, found = {}, {}
        for q0 in self.lent:
            tape = [0] * 8; pos = 0; q = q0; r = None; maxpos = -1; events = {}; minsince = {}
            for i in range(STEPS):
                if pos >= len(tape): tape += [0] * 16
                if pos > maxpos:
                    maxpos = pos
                    if left_forever(T, q): r = 'E'; break
                    if pos >= WIN:
                        key = (q, tuple(tape[pos - WIN:pos]))
                        hit = next((P1 for P1 in events.get(key, []) if minsince[P1][0] >= P1 - WIN), None)
                        if hit is not None:
                            found[(q, tuple(reversed(key[1])))] = i - minsince[hit][1]
                            r = 'E'; break
                        events.setdefault(key, []).append(pos); minsince[pos] = [pos, i]
                a = T[(q, tape[pos])]
                if a is None: r = 'H'; break
                tape[pos] = a[0]; pos += 1 if a[1] == 'L' else -1; q = a[2]
                for P1 in minsince:
                    if pos < minsince[P1][0]: minsince[P1][0] = pos
                if pos < 0: r = (q, tuple(tape)); break
            if r is None:
                raise Fail("V' fails: a visit on the blank word does not end")
            base[q0] = r
        return base, found

    def word_visit(self, q0, word):
        """the visit from q0 on word, simulated as blank_visits does, translated cyclers looked
        for past the word: H, E, (r, word left) or None; the cyclers found go to self.found"""
        T = self.T
        tape = list(word) + [0] * 8; pos = 0; q = q0; maxpos = -1; events = {}; minsince = {}
        n0 = len(word)
        for i in range(STEPS):
            if pos >= len(tape): tape += [0] * 16
            if pos > maxpos:
                maxpos = pos
                if pos >= n0:
                    if left_forever(T, q): return 'E'
                    if pos >= max(n0, WIN):
                        key = (q, tuple(tape[pos - WIN:pos]))
                        hit = next((P1 for P1 in events.get(key, []) if minsince[P1][0] >= P1 - WIN), None)
                        if hit is not None:
                            self.found[(q, tuple(reversed(key[1])))] = i - minsince[hit][1]
                            return 'E'
                        events.setdefault(key, []).append(pos); minsince[pos] = [pos, i]
            a = T[(q, tape[pos])]
            if a is None: return 'H'
            tape[pos] = a[0]; pos += 1 if a[1] == 'L' else -1; q = a[2]
            for P1 in minsince:
                if pos < minsince[P1][0]: minsince[P1][0] = pos
            if pos < 0: return (q, tuple(tape))
        return None

    def sim_visits(self):
        """the visits on the full keys of tails that describe a word of extent 1 to sim,
        simulated; the table covers each at every key that describes the word (Lean's simAt)"""
        self.simwords = sorted({f[0] for q, f in self.fullkeys if self.issim(f) and ext(f[0]) > 0})
        for q, f in self.fullkeys:
            if not self.issim(f) or ext(f[0]) == 0: continue
            p = f[0]
            b = self.word_visit(q, p)
            if b is None: raise Fail("V' fails: a visit on a short word does not end")
            if b == 'E': continue
            for (q1, A), outs in self.S.items():
                if q1 != q or not self.describes(A, p): continue
                if b == 'H':
                    ok = None in outs
                else:
                    r, w = b
                    mp = self.mu(p[len(A[0]):], 0)
                    ok = any(o is not None and o[0] == r and self.describes(o[1], w) and
                             (o[2] >= self.cap or ext(w) <= ext(p) + o[2]) and
                             (not self.ranked or self.D[((q1, A), o)] is None or
                              self.mu(w[len(o[1][0]):], 0) <= mp + self.D[((q1, A), o)])
                             for o in outs)
                if not ok: raise Fail("V' fails: the table misses a simulated visit")

    # ---- the table, as a least fixpoint over the keys looked up ----
    def key(self, k):
        if k not in self.S:
            self.S[k] = set(); self.deps[k] = set(); self.work.append(k)
        return self.S[k]

    # ---- weights ----
    def mu(self, v, l):
        """the weight of v on top of a word of class l"""
        s = 0
        for x in reversed(v):
            s += self.wt[l][x]; l = self.dfa[l][x]
        return s

    def cut(self, w, a):
        """what a step right writing w over a moves past the new prefix (Lean's cutW)"""
        q = (w,) + a[0]
        return self.mu(q[len(self.cons(w, a)[0]):], a[1])

    def procd(self, q, x, a, G, reader=None, memo=None, stack=None):
        """the outcomes of the abstract cell process from (q, x) over a, G the growth so
        far: None, or (r, word left, growth of the rest); each with the most the weight past
        the prefix grows"""
        if memo is None: memo = {}; stack = set()
        st = (q, x, a, G)
        if st in memo: return memo[st]
        if st in stack: raise Fail("V' fails: visit cell graph has a cycle")
        stack.add(st)
        t = self.T[(q, x)]
        res = {}
        if t is None: res[None] = None
        else:
            w, dr, q2 = t
            if dr == 'R':
                res[(q2, self.cons(w, a), G)] = self.cut(w, a)
            else:
                k2 = (q2, a)
                outs = self.key(k2)
                if reader is not None: self.deps[k2].add(reader)
                for o in list(outs):
                    if o is None: res[None] = None; continue
                    d0 = self.D[(k2, o)]
                    for oo, dd in self.procd(o[0], w, o[1], self.gadd(G, o[2]), reader, memo, stack).items():
                        v = None if oo is None else dadd(d0, dd)
                        res[oo] = v if oo not in res else dmax(res[oo], v)
        stack.discard(st)
        memo[st] = res
        return res

    def proc(self, q, x, a, G, reader=None):
        return set(self.procd(q, x, a, G, reader))

    def wgrow(self, A, x, a0, o):
        """the growth bound of the word for a cell-process outcome o = (r, A', G)"""
        r, A2, G = o
        if A[1] == 0 and A2[1] == 0:
            return min(self.cap, max(0, ext(A2[0]) - ext(A[0])))
        return min(self.cap, G + (1 if x == 0 and self.isblank(a0) else 0))

    def evaluate(self, k):
        """the outcomes of a key, each with its weight bound"""
        q, A = k
        if self.isblank(A):
            b = self.base[q]
            if b == 'H': return {None: None}
            if b == 'E': return {}
            r, word = b
            f = self.full(word)
            return {(r, f, min(self.cap, ext(word))): self.mu(word[len(f[0]):], 0)}
        new = {}
        for x, a0 in self.heads(A):
            hw = 0 if A[0] else -self.wt[a0[1]][x]
            for o, d in self.procd(q, x, a0, 0, reader=k).items():
                if o is None: new[None] = None; continue
                oo = (o[0], o[1], self.wgrow(A, x, a0, o))
                v = dadd(d, hw)
                new[oo] = v if oo not in new else dmax(new[oo], v)
        return new

    def fixpoint(self):
        while self.work:
            k = self.work.pop()
            ch = False
            for o, d in self.evaluate(k).items():
                if o not in self.S[k]:
                    self.S[k].add(o); self.D[(k, o)] = d; ch = True
                elif o is not None:
                    nd = dmax(self.D[(k, o)], d)
                    if nd != self.D[(k, o)]: self.D[(k, o)] = nd; ch = True
            if ch:
                for k2 in self.deps[k]:
                    self.work.append(k2)

    # ---- cell graphs ----
    def succ(self, u):
        q, x, a = u
        t = self.T[(q, x)]
        if t is None or t[1] == 'R': return []
        w, _, q2 = t
        return [(o[0], w, o[1]) for o in self.S[(q2, a)] if o is not None]

    def depth(self, starts):
        """the most sub-visits on a path of the cell graph from starts (None on a cycle)"""
        dep = self.dep
        for u0 in starts:
            if u0 in dep: continue
            stack = [(u0, iter(self.succ(u0)))]; onstack = {u0}
            while stack:
                u, it = stack[-1]
                v = next(it, None)
                if v is None:
                    stack.pop(); onstack.discard(u)
                    t = self.T[(u[0], u[1])]
                    dep[u] = 0 if t is None or t[1] == 'R' else 1 + max([dep[s] for s in self.succ(u)] + [0])
                    continue
                if v in onstack: return None
                if v not in dep:
                    stack.append((v, iter(self.succ(v)))); onstack.add(v)
        return max([dep[u] for u in starts] + [0])

    def paths(self, u):
        """the nodes a recursion over every path from u visits (the kernel's cost)"""
        if u not in self.pathc:
            self.pathc[u] = 1 + sum(self.paths(v) for v in self.succ(u))
        return self.pathc[u]

    # ---- everything ----
    def analyze(self):
        K, T = self.K, self.T
        self.base, self.found = self.blank_visits()
        self.fullkeys = [(q, f) for q in self.lent for l in sorted(self.R - {0}) for f in self.allref(K, (), l)]
        # V' explores the cell process of every full nonblank key; W the cell process from
        # every state and symbol over ([], $) and ([], +); A the walk over blanks
        wstarts = [(q, x, ((), l)) for q in range(self.m) for x in range(self.n) for l in range(self.d)]
        vstarts = [(q, x, a0) for q, f in self.fullkeys for x, a0 in self.heads(f)]
        starts = [(q, ((), l)) for q in self.rent for l in range(self.d)]
        while True:
            self.fixpoint()
            n0 = len(self.S)
            for q, x, a in vstarts + wstarts:
                self.proc(q, x, a, 0)
            succw = {}; todo = list(starts); seen = set(starts)
            while todo:
                u = todo.pop()
                succw[u] = {None if o is None else (o[0], o[1]) for o in self.proc(u[0], 0, u[1], 0)}
                for v in succw[u]:
                    if v is None or v in seen: continue
                    seen.add(v); todo.append(v)
            if len(self.S) == n0: break
        # the table is closed now; visits on tails leave tails
        for (q, A), outs in self.S.items():
            if self.rtype(A) and any(o is not None and not self.rtype(o[1]) for o in outs):
                raise Fail("V' fails: a visit on a tail leaves a word that is not one")
        self.sim_visits()
        # cell graphs
        self.dep = {}
        tstarts = [(q, x, a0) for (q, A) in self.S if not self.isblank(A) for x, a0 in self.heads(A)]
        gstarts = [(q, 0, a) for q, a in succw]
        d1 = self.depth(vstarts + tstarts)
        if d1 is None: raise Fail("V' fails: visit cell graph has a cycle")
        d2 = self.depth(wstarts + gstarts)
        if d2 is None: raise Fail('W fails: walk cell graph has a cycle')
        self.fuel = max(d1, d2) + 1
        # V': call edges and the potential
        self.potential()
        # A: glider and nodes
        G = set(succw); changed = True
        while changed:
            changed = False
            for u in list(G):
                if any(v is None or v not in G for v in succw[u]):
                    G.discard(u); changed = True
        if self.ranked:
            self.ranked_walk(succw, G)
        else:
            depth = {}
            sys.setrecursionlimit(100000)
            def dp(u, stack=()):
                if u in G: return 0
                if u not in depth:
                    if u in stack: raise Fail('A fails at K=%d: a cycle outside the glider' % K)
                    depth[u] = 1 + max([dp(v, stack + (u,)) for v in succw[u] if v is not None] + [0])
                return depth[u]
            for s in starts: dp(s)
            self.nodes = {u: (d, 0) for u, d in depth.items()}; self.scale = 0
        self.glider = G; self.walk = len(succw)
        self.pathc = {}
        self.cost = sum(self.paths(u) for u in vstarts + tstarts + wstarts + gstarts)
        return 'pass'

    def ranked_walk(self, succw, G):
        """A with cycles outside the glider, each round losing weight past the prefix: levels
        are the strongly connected parts (sinks first), potentials longest paths"""
        succ = {}
        for u in succw:
            e = {}
            for o, d in self.procd(u[0], 0, u[1], 0).items():
                v = None if o is None else (o[0], o[1])
                if v is None: continue
                e[v] = d if v not in e else dmax(e[v], d)
            succ[u] = e
        nodes = [u for u in succw if u not in G]
        index = {}; low = {}; onst = set(); stk = []; comps = []; c = 0
        for s0 in nodes:
            if s0 in index: continue
            index[s0] = low[s0] = c; c += 1; stk.append(s0); onst.add(s0)
            work = [(s0, iter([v for v in succ[s0] if v not in G]))]
            while work:
                u, it = work[-1]
                v = next(it, None)
                if v is not None:
                    if v not in index:
                        index[v] = low[v] = c; c += 1; stk.append(v); onst.add(v)
                        work.append((v, iter([y for y in succ[v] if y not in G])))
                    elif v in onst: low[u] = min(low[u], index[v])
                    continue
                work.pop()
                if work: low[work[-1][0]] = min(low[work[-1][0]], low[u])
                if low[u] == index[u]:
                    comp = []
                    while True:
                        y = stk.pop(); onst.discard(y); comp.append(y)
                        if y == u: break
                    comps.append(comp)
        scale = len(nodes) + 1
        level, phi = {}, {}
        self.ncyc = 0
        for li, comp in enumerate(comps):
            cs = set(comp)
            for u in comp: level[u] = li; phi[u] = 0
            inner = [(u, v, d) for u in comp for v, d in succ[u].items() if v in cs]
            if not inner: continue
            self.ncyc += 1
            if any(d is None for _, _, d in inner):
                raise Fail('A fails at K=%d: an unbounded step on a ranked cycle' % self.K)
            for it in range(len(comp) + 1):
                chg = False
                for u, v, d in inner:
                    if phi[v] + scale * d + 1 > phi[u]:
                        phi[u] = phi[v] + scale * d + 1; chg = True
                if not chg: break
            if chg: raise Fail('A fails at K=%d: a ranked cycle that does not lose weight' % self.K)
        for u in nodes:
            for v, d in succ[u].items():
                assert v in G or level[v] < level[u] or (level[v] == level[u] and d is not None
                                                         and phi[v] + scale * d < phi[u])
        self.nodes = {u: (level[u], phi[u]) for u in nodes}; self.scale = scale

    def potential(self):
        """edges k -> (q2, f) with a weight w: pot k >= pot f + w; longest paths"""
        K, cap = self.K, self.cap
        fullset = set(self.fullkeys)
        B = len(self.fullkeys) + 1
        edges = {}
        vw = self.vw
        vkeys = [k for k in self.fullkeys if not self.issim(k[1])]
        for k in vkeys:
            q, f = k
            out = {}
            mf = self.mu(f[0], f[1])
            todo = [(q, x, a0, 0, 0 if f[0] else -self.wt[a0[1]][x]) for x, a0 in self.heads(f)]; done = set()
            while todo:
                st = todo.pop()
                if st in done: continue
                done.add(st); q1, x1, a1, g1, D1 = st
                t = self.T[(q1, x1)]
                if t is None or t[1] == 'R': continue
                w, _, q2 = t
                delta = None if D1 is None else self.mu(a1[0], a1[1]) - mf + D1
                for f2 in self.refine(a1):
                    if self.issim(f2): continue
                    cands = []
                    if g1 < cap: cands.append((g1 - 1) * B + 1)
                    if f2[1] == 0: cands.append((ext(f2[0]) - self.lo(f)) * B + 1)
                    k2 = (q2, f2)
                    assert k2 in fullset
                    wt = min(cands) if cands else None   # None: only a lower stratum will do
                    if vw:
                        if delta is not None and delta < 0: wt = float('-inf')   # the weight falls
                        elif delta is None or delta > 0: wt = None
                    if k2 not in out: out[k2] = wt
                    elif out[k2] is not None and (wt is None or wt > out[k2]): out[k2] = wt   # every edge must hold
                for o in self.S[(q2, a1)]:
                    if o is None: continue
                    todo.append((o[0], w, o[1], self.gadd(g1, o[2]),
                                 dadd(D1, self.D[((q2, a1), o)]) if vw else 0))
            edges[k] = out
        pot = {k: 0 for k in vkeys}
        # Bellman-Ford on strongly connected components, in topological order (sinks first)
        index = {}; low = {}; onst = set(); st = []; comps = []; cnt = [0]
        sys.setrecursionlimit(100000)
        def strong(v):
            index[v] = low[v] = cnt[0]; cnt[0] += 1; st.append(v); onst.add(v)
            for w2 in edges[v]:
                if w2 not in index:
                    strong(w2); low[v] = min(low[v], low[w2])
                elif w2 in onst:
                    low[v] = min(low[v], index[w2])
            if low[v] == index[v]:
                comp = []
                while True:
                    x = st.pop(); onst.discard(x); comp.append(x)
                    if x == v: break
                comps.append(comp)
        for v in vkeys:
            if v not in index: strong(v)
        rank = {}
        for comp in comps:   # Tarjan emits sinks first
            cs = set(comp)
            r = 0
            for v in comp:
                for w2, wt in edges[v].items():
                    if wt is None and (w2 in cs or not self.strata):
                        raise Fail("V' fails: a sub-visit after unbounded growth on a + word")
                    if w2 not in cs:
                        r = max(r, rank[w2] + (1 if wt is None else 0))
            # an edge to a lower stratum holds whatever the potentials; one to the same
            # stratum carries its weight
            for v in comp:
                rank[v] = r
            for v in comp:
                pot[v] = max([pot[w2] + wt for w2, wt in edges[v].items()
                              if w2 not in cs and rank[w2] == r] + [0])
            for it in range(len(comp) + 1):
                ch = False
                for v in comp:
                    for w2, wt in edges[v].items():
                        if w2 in cs and pot[w2] + wt > pot[v]:
                            pot[v] = pot[w2] + wt; ch = True
                if not ch: break
            if ch: raise Fail("V' fails: a call cycle without net descent")
        for k in vkeys:
            for k2, wt in edges[k].items():
                assert rank[k2] < rank[k] or (rank[k2] == rank[k] and pot[k] >= pot[k2] + wt)
        self.B, self.pot, self.rank = B, pot, rank
        self.nedges = sum(len(e) for e in edges.values())


def analyze(spec, K, dfa=DFA2, R=None, strata=False, wt=None, vw=False, sim=0):
    M = Machine(spec, K, dfa=dfa, R=R, strata=strata, wt=wt, vw=vw, sim=sim)
    try:
        return M.analyze(), M
    except Fail as e:
        return str(e), M


# ---- classes learnt from the visits on sampled tails ----
def norm(t):
    t = list(t)
    while t and t[-1] == 0: t.pop()
    return tuple(t)


def run_visit(T, u, q0, steps=20000):
    """the visit from q0 on the word u: ('H' | 'E' | '?', None) or (r, word left)"""
    tape = list(u) + [0] * 4; pos = 0; q = q0
    for i in range(steps):
        if pos >= len(tape): tape += [0] * 16
        if all(x == 0 for x in tape[pos:]) and left_forever(T, q): return 'E', None
        a = T[(q, tape[pos])]
        if a is None: return 'H', None
        tape[pos] = a[0]; pos += 1 if a[1] == 'L' else -1; q = a[2]
        if pos < 0: return q, norm(tape)
    return '?', None


def sample_tails(T, lent, N=150, maxlen=24):
    """the words the visits reach from the blank word, breadth first"""
    from collections import deque
    R = {(): None}; todo = deque([()])
    while todo and len(R) < N:
        u = todo.popleft()
        for q in lent:
            r, v = run_visit(T, u, q)
            if v is not None and len(v) <= maxlen and v not in R:
                R[v] = None; todo.append(v)
    return list(R)


WILD = ('?', 'x')


def compat(a, b):
    if a in WILD or b in WILD: return True
    if isinstance(a, tuple) and isinstance(b, tuple):
        return len(a) == len(b) and all(compat(x, y) for x, y in zip(a, b))
    return a == b


def join(a, b):
    if a in WILD: return b
    if b in WILD: return a
    if isinstance(a, tuple): return tuple(join(x, y) for x, y in zip(a, b))
    return a


def learn_dfa(T, lent, tails, depth=1):
    """a reverse DFA, and its classes but the dead one as R: the suffixes of the tails, each
    labelled by the states the visits on it come back in (with depth 2, also the labels of the
    words they leave), merged as in RPNI (red and blue states, folding, labels compatible), the
    blank word kept alone; transitions never seen go to a dead class"""
    S = set()
    for t in tails:
        for i in range(len(t) + 1): S.add(norm(t[i:]))
    S = sorted(S, key=lambda u: (len(u), u))
    runs = {u: [run_visit(T, u, q) for q in lent] for u in S}
    sig = {u: tuple(r for r, _ in runs[u]) for u in S}
    for _ in range(depth - 1):
        sig = {u: (tuple(r for r, _ in runs[u]),
                   tuple('-' if v is None else sig.get(v, 'x') for _, v in runs[u])) for u in S}
    idx = {u: i for i, u in enumerate(S)}
    lab = {i: sig[u] for u, i in idx.items()}
    tr = {i: {} for i in range(len(S))}
    for u in S:
        for x in (0, 1):
            v = norm((x,) + u)
            if v != u and v in idx: tr[idx[u]][x] = idx[v]
    par = {}

    def find(i):
        while par.get(i, i) != i: i = par[i]
        return i

    def try_merge(a, b):
        p2 = {}; t2 = {}; l2 = {}

        def f(i):
            i = find(i)
            while p2.get(i, i) != i: i = p2[i]
            return i
        stack = [(a, b)]
        while stack:
            x, y = stack.pop()
            x, y = f(x), f(y)
            if x == y: continue
            if x == 0 or y == 0: return None
            lx, ly = l2.get(x, lab[x]), l2.get(y, lab[y])
            if not compat(lx, ly): return None
            l2[x] = join(lx, ly); p2[y] = x
            tx = t2.get(x, dict(tr[x])); ty = t2.get(y, dict(tr[y]))
            for s2, t in ty.items():
                if s2 in tx: stack.append((tx[s2], t))
                else: tx[s2] = t
            t2[x] = tx
        return p2, t2, l2
    red = [0]
    while True:
        blues = sorted({find(t) for r in red for t in tr[r].values()} - set(red))
        if not blues: break
        b = blues[0]
        for r in red:
            res = try_merge(r, b)
            if res is None: continue
            p2, t2, l2 = res
            par.update(p2); tr.update(t2); lab.update(l2)
            for x in tr: tr[x] = {s2: find(t) for s2, t in tr[x].items()}
            break
        else:
            red.append(b)
    cls = {r: i for i, r in enumerate(red)}
    dead = len(cls)
    dfa = []
    for r in red:
        row = []
        for x in (0, 1):
            if r == 0 and x == 0: row.append(0)
            elif x in tr[r]: row.append(cls[find(tr[r][x])])
            else: row.append(dead)
        dfa.append(tuple(row))
    dfa.append((dead, dead))
    return tuple(dfa), frozenset(range(dead))


def ktest_dfa(tails, k):
    """the k-testable language of the tails: a word whose windows of length k (of the word
    followed by an end mark) are all windows of a tail, and whose short ends are ends of tails;
    the classes are the front k-1 cells of the far part, and a dead class"""
    F, Short = set(), set()
    for t in tails:
        u = ''.join(map(str, t)) + '$'
        for i in range(len(u)):
            if len(u) - i >= k: F.add(u[i:i + k])
            else: Short.add(u[i:])
    DEAD = 'X'
    def nxt(w, y):
        if w == DEAD: return DEAD
        if w == '$' and y == 0: return '$'
        v = str(y) + w
        if len(v) >= k: return v[:k - 1] if v[:k] in F else DEAD
        return v if v in Short else DEAD
    idx = {'$': 0}; order = ['$']; i = 0
    while i < len(order):
        w = order[i]; i += 1
        for y in (0, 1):
            v = nxt(w, y)
            if v not in idx: idx[v] = len(idx); order.append(v)
    if DEAD not in idx: idx[DEAD] = len(idx); order.append(DEAD)
    dfa = tuple(tuple(idx[nxt(w, y)] for y in (0, 1)) for w in order)
    return dfa, frozenset(i for w, i in idx.items() if w != DEAD)


def candidates(spec):
    """the class structures tried, cheapest first: $/+ and every class a tail, then the learnt
    DFAs with the dead class outside R, and with every class a tail"""
    yield DFA2, None, (3, 4, 5, 6, 7)
    T, m = table(spec)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    tails = sample_tails(T, lent)
    seen = set()
    for dp in (1, 2):
        dfa, R = learn_dfa(T, lent, tails, dp)
        if dfa in seen: continue
        seen.add(dfa)
        yield dfa, R, (3, 5)
        yield dfa, None, (3, 5)
    for k in (2, 3, 4, 5):
        dfa, R = ktest_dfa(tails, k)
        if dfa in seen: continue
        seen.add(dfa)
        yield dfa, R, (3, 5)


def search(spec, limit=10):
    """the first candidate that passes, with strata: (verdict, K, dfa, R, M)"""
    import signal
    def alarm(*a): raise TimeoutError
    signal.signal(signal.SIGALRM, alarm)
    last = None
    for dfa, R, Ks in candidates(spec):
        for K in Ks:
            signal.alarm(limit)
            try:
                r, M = analyze(spec, K, dfa, R, strata=True)
            except TimeoutError:
                r, M = 'timeout', None
            finally:
                signal.alarm(0)
            if r == 'pass': return r, K, dfa, R, M
            if last is None or r != 'timeout': last = r
    return last, None, None, None, None


def search_row(spec):
    """a line of --search: both sides of a machine"""
    import time
    t = time.time(); res = []
    for side, sp in (('L', spec), ('R', mirror(spec))):
        r, K, dfa, R, M = search(sp)
        res.append('\t'.join([side, r, str(K), repr(dfa).replace(' ', ''),
                               repr(sorted(R)).replace(' ', '') if R is not None else 'all',
                               str(M.cost) if M else '-']))
    return '%s\t%s\t%.2f' % (spec, '\t'.join(res), time.time() - t)


def best(spec, Ks=(7,)):
    """the first K that passes, or the last verdict"""
    for K in Ks:
        r, M = analyze(spec, K)
        if r == 'pass': return r, K, M
    return r, K, M


# ---------------------------------------------------------------- Lean

def wcode(q, p, m, n=2):
    return sum((x + 1) * (n + 1) ** i for i, x in enumerate(p)) * m + q


def acode(q, a, m, nc):
    return wcode(q, a[0], m) * nc + a[1]


def ocode(o, m, cap, nc):
    return 0 if o is None else (acode(o[0], o[1], m, nc) * (cap + 1) + o[2]) + 1


def lean_bt(items, ind):
    if not items: return ['.leaf']
    i = len(items) // 2
    k, e = items[i]
    if len(items) == 1: return [f'.node .leaf {k} {e} .leaf']
    pad = ' ' * (ind + 2)
    out = ['.node']
    for part in (items[:i], None, items[i + 1:]):
        if part is None: out.append(pad + f'{k} {e}'); continue
        t = lean_bt(part, ind + 3)
        if t == ['.leaf']: out.append(pad + '.leaf'); continue
        out.append(pad + '(' + t[0]); out += t[1:]; out[-1] += ')'
    return out


def lean_cert(M, side, name):
    from walkcert import tail_runs
    m, cap, nc = M.m, M.cap, max(2, M.d)
    w = lambda p: '[' + ', '.join(map(str, p)) + ']'
    aw = lambda a: f'({w(a[0])}, {a[1]})'
    o = lambda x: 'none' if x is None else f'(some ({x[0]}, {aw(x[1])}, {x[2]}))'
    def dv(k, x):
        d = M.D.get((k, x)) if M.ranked and x is not None else None
        return 'none' if d is None else (f'some {d}' if d >= 0 else f'some ({d})')
    def outs(k, v):
        t = lean_bt(sorted((ocode(x, m, cap, nc), f'({o(x)}, {dv(k, x)})') for x in v), 0)
        return ' '.join(s.strip() for s in t)
    par = lambda t: t if t == '.leaf' else '(' + t + ')'
    tab = sorted((acode(q, a, m, nc), f'({q}, {aw(a)}, {par(outs((q, a), v))})') for (q, a), v in M.S.items())
    pot = sorted((acode(q, a, m, nc), f'({q}, {aw(a)}, {v})') for (q, a), v in M.pot.items() if v)
    rk = sorted((acode(q, a, m, nc), f'({q}, {aw(a)}, {v})') for (q, a), v in M.rank.items() if v)
    gl = sorted((acode(q, a, m, nc), f'({q}, {aw(a)})') for q, a in M.glider)
    nd = sorted((acode(q, a, m, nc), f'({q}, {aw(a)}, {l}, {f})') for (q, a), (l, f) in M.nodes.items())
    tcs = sorted((q, P, f) for (q, P), f in M.found.items())
    esc = [q for q in range(m) if left_forever(M.T, q)]
    bfuel = tail_runs(M.T, M.lent, [()] + list(getattr(M, 'simwords', [])), [(q, P) for q, P, f in tcs]) + 1
    lines = [f'def {name} : Extent.Cert {m} 2 where',
             f'  mirror := {"true" if side == "R" else "false"}',
             f'  K := {M.K}', f'  cap := {cap}', f'  fuel := {M.fuel}',
             f'  esc := {w(esc)}',
             '  tcs := [' + ', '.join(f'({q}, {w(P)}, {f})' for q, P, f in tcs) + ']',
             f'  bfuel := {bfuel}', f'  B := {M.B}',
             '  dfa := ⟨[' + ', '.join(w(r) for r in M.dfa) + ']⟩',
             f'  tl := {w(sorted(M.R - {0}))}',
             '  wt := [' + (', '.join(w(r) for r in M.wt) if M.ranked else '') + ']',
             f'  wv := {"true" if M.vw else "false"}',
             f'  scale := {M.scale}'] + ([f'  sim := {M.sim}'] if M.sim else [])
    for field, items in (('table', tab), ('pot', pot), ('rk', rk), ('glider', gl), ('nodes', nd)):
        t = lean_bt(items, 2)
        lines.append(f'  {field} := ' + t[0]); lines += t[1:]
    return '\n'.join(lines)


def lean_entry(spec, side, K, name, dfa=DFA2, R=None, wt=None, vw=False, sim=0):
    from walkcert import lean_tm
    r, M = analyze(mirror(spec) if side == 'R' else spec, K, dfa, R, strata=True, wt=wt, vw=vw, sim=sim)
    assert r == 'pass', (spec, side, K, r)
    return '\n\n'.join([
        lean_tm(spec, name), lean_cert(M, side, name + '_cert'),
        f'theorem {name}_check : Extent.check {name} {name}_cert = true := by decide +kernel',
        f'theorem {name}_decided : MachineDecidedBy {name} (Extent.decide {name} {name}_cert {name}_check) :=\n'
        f'  Extent.decided {name}_check']) + '\n'


def lean_module(ns, rows, doc):
    out = ['import Utmost.Extent', '', '/-!', doc, '-/', '', 'set_option maxRecDepth 100000',
           'set_option maxHeartbeats 0', '', f'namespace {ns}', '', 'open Utmost', '']
    for name, spec, side, K, dfa, R, wt, vw, sim in rows:
        out.append(lean_entry(spec, side, K, name, dfa, R, wt, vw, sim))
    out.append(f'end {ns}')
    return '\n'.join(out) + '\n'


def parse_wt(f):
    if f in ('-', 'none'): return None
    return f if f in ('ones', 'zeros', 'ext') else eval(f)


def parse_row(f):
    """machine, side, K, and optionally the DFA's rows, R ('all': every class), the
    weights of a ranked walk ('-': none), whether the measure of visits weighs the
    word first ('vw') and the extent up to which visits are simulated ('-': 0)"""
    dfa = eval(f[3]) if len(f) > 3 else DFA2
    R = None if len(f) <= 4 or f[4] == 'all' else frozenset(eval(f[4]))
    wt = parse_wt(f[5]) if len(f) > 5 else None
    vw = len(f) > 6 and f[6] == 'vw'
    sim = int(f[7]) if len(f) > 7 and f[7] != '-' else 0
    return (f[0], f[1], int(f[2]), dfa, R, wt, vw, sim)


def pass_rows(path):
    return [parse_row(line.rstrip('\n').split('\t')) for line in open(path)
            if not line.startswith('machine')]


if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--search':
        # one machine per line of FILE; the first passing candidate of each side, with strata
        import time
        from multiprocessing import Pool
        specs = [l.split()[0] for l in open(args[1]) if '_' in l.split()[0]]
        with Pool(int(args[2]) if len(args) > 2 else 4) as pool:
            for line in pool.imap_unordered(search_row, specs, chunksize=1):
                print(line, flush=True)
    elif args and args[0] == '--sweep':
        import time
        Ks = tuple(int(k) for k in args[2:]) or (7,)
        for line in open(args[1]):
            spec = line.split()[0]
            if spec == 'machine' or '_' not in spec: continue
            t = time.time()
            res = []
            for sp in (spec, mirror(spec)):
                r, K, M = best(sp, Ks)
                res.append('pass K=%d fuel=%d cost=%d' % (K, M.fuel, M.cost) if r == 'pass' else r)
            print('%s\t%s\t%s\t%.2f' % (spec, res[0], res[1], time.time() - t), flush=True)
    elif args and args[0] == '--test':
        lines = open(args[1]).read().splitlines() if args[1].endswith('.txt') else args[1:]
        rows = [(f'm{i}', *parse_row(l.split())) for i, l in enumerate(lines)]
        print(lean_module('ExtentTest', rows, 'Scratch checks.'), end='')
    elif args and args[0] == '--emit':
        # parts of at most BUDGET bytes of certificates (a larger certificate alone), so that
        # the kernel checks of the costly ones run side by side
        import os
        path, root = args[1], args[2]
        budget = int(args[3]) if len(args) > 3 else 400000
        rows = pass_rows(path)
        os.makedirs(os.path.join(root, 'Generated', 'Extent'), exist_ok=True)
        for f in os.listdir(os.path.join(root, 'Generated', 'Extent')):
            os.remove(os.path.join(root, 'Generated', 'Extent', f))
        entries = [lean_entry(spec, side, K, f'x{i + 1}', dfa, R, wt, vw, sim)
                   for i, (spec, side, K, dfa, R, wt, vw, sim) in enumerate(rows)]
        groups, cur, size = [], [], 0
        for i, e in enumerate(entries):
            if cur and size + len(e) > budget:
                groups.append(cur); cur, size = [], 0
            cur.append(i); size += len(e)
        if cur: groups.append(cur)
        parts = []
        for j, g in enumerate(groups):
            part = f'Part{j}'
            parts.append(part)
            doc = (f'Emitted by `decidability/docket4x2/extcert.py --emit` from rows {g[0] + 1} to '
                   f'{g[-1] + 1} of `decidability/data/{os.path.basename(path)}`:\n'
                   'the extent family decides each machine, its certificate checked in the kernel.')
            body = '\n'.join(['import Utmost.Extent', '', '/-!', doc, '-/', '', 'set_option maxRecDepth 100000',
                              'set_option maxHeartbeats 0', '', f'namespace Generated.Extent.{part}', '',
                              'open Utmost', ''] + [entries[i] for i in g] + [f'end Generated.Extent.{part}']) + '\n'
            open(os.path.join(root, 'Generated', 'Extent', part + '.lean'), 'w').write(body)
        open(os.path.join(root, 'Generated', 'Extent.lean'), 'w').write(
            ''.join(f'import Generated.Extent.{p}\n' for p in parts) +
            f'\n/-! The {len(rows)} machines of `decidability/data/{os.path.basename(path)}`, decided by the extent family. -/\n')
        print(f'{len(rows)} machines in {len(parts)} parts', file=sys.stderr)
    else:
        K = 7; mir = False
        while args and (args[0].startswith('-K') or args[0] == '--mirror'):
            a = args.pop(0)
            if a.startswith('-K'): K = int(a[2:])
            else: mir = True
        for spec in args:
            r, M = analyze(mirror(spec) if mir else spec, K)
            extra = ''
            if r == 'pass':
                extra = ' (keys %d, outs %d, fuel %d, B %d, edges %d, walk %d, glider %d, cost %d)' % (
                    len(M.S), sum(len(v) for v in M.S.values()), M.fuel, M.B, M.nedges, M.walk,
                    len(M.glider), M.cost)
            print(spec, '(mirrored)' if mir else '', r + extra)
