"""desc.py: a Descent check (Utmost/Descent.lean) over hand-built side automata, with bad-cycle reports.

Side automata read a half-tape from the far end toward the head (Mitm.classL / classR); state 0 is the
initial state and must be fixed by a blank. Components are objects with .init and .step(state, sym);
a product is built by BFS. N (the closed set) and E (the exempt set) are predicates on concrete
summaries the components expose. Marked = E and not N. The check passes iff no cycle of the class graph
outside N goes through a marked class; then g = longest marked path.
"""
import sys, itertools
from collections import defaultdict, deque

def parse(m):
    tm = {}
    for q, p in enumerate(m.split('_')):
        for x in range(2):
            t = p[3 * x:3 * x + 3]
            tm[q, x] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm

class Auto:
    """Explicit DFA from a component: states numbered by BFS, 0 the initial one."""
    def __init__(self, comp, n=2, limit=200000):
        self.comp = comp
        init = comp.init
        assert comp.step(init, 0) == init, 'blank must fix the initial state'
        self.idx = {init: 0}; self.st = [init]; self.d = []; self.wit = {0: []}
        dq = deque([0])
        while dq:
            i = dq.popleft()
            row = []
            for x in range(n):
                s2 = comp.step(self.st[i], x)
                if s2 not in self.idx:
                    self.idx[s2] = len(self.st); self.st.append(s2)
                    self.wit[self.idx[s2]] = self.wit[i] + [x]
                    dq.append(self.idx[s2])
                    if len(self.st) > limit: raise RuntimeError('too many states')
                row.append(self.idx[s2])
            self.d.append(row)
        self.k = len(self.st)
        self.pred = defaultdict(list)
        for a in range(self.k):
            for x in range(n):
                self.pred[self.d[a][x]].append((a, x))

class Prod:
    def __init__(self, *cs): self.cs = cs; self.init = tuple(c.init for c in cs)
    def step(self, s, x): return tuple(c.step(si, x) for c, si in zip(self.cs, s))

class Win:
    """The cells read so far: exact while at most J+K long (leading blanks skipped), then the first K (far)
    and last J (near). State: ('b',) blank, ('e', word) exact, ('w', far, near)."""
    def __init__(self, K, J): self.K, self.J = K, J; self.init = ('b',)
    def step(self, s, x):
        if s[0] == 'b': return s if x == 0 else ('e', (x,))
        if s[0] == 'e':
            w = s[1] + (x,)
            if len(w) <= self.K + self.J: return ('e', w)
            return ('w', w[:self.K], w[len(w) - self.J:] if self.J else ())
        far, near = s[1], s[2]
        return ('w', far, (near + (x,))[1:] if self.J else ())

def near(s, j):
    """The j cells nearest the head (blank-padded), from a Win state, nearest last; None if unknown."""
    if s[0] == 'b': return (0,) * j
    if s[0] == 'e':
        w = (0,) * j + s[1]; return w[len(w) - j:]
    nr = s[2]
    if len(nr) >= j: return nr[len(nr) - j:]
    return None

def exact(s):
    """The whole half-tape (far to near) if known, else None."""
    if s[0] == 'b': return ()
    if s[0] == 'e': return s[1]
    return None

def check(M, LA, RA, inN, inE, kind='right', verbose=True, maxshow=3):
    tm = parse(M)
    nodes = []
    idx = {}
    for a in range(LA.k):
        for q in range(4):
            for s in range(2):
                for b in range(RA.k):
                    idx[a, q, s, b] = len(nodes); nodes.append((a, q, s, b))
    nN = [inN(LA.st[a], q, s, RA.st[b]) for (a, q, s, b) in nodes]
    mk = [(not nN[i]) and inE(LA.st[a], q, s, RA.st[b]) for i, (a, q, s, b) in enumerate(nodes)]
    succ = [[] for _ in nodes]
    for i, (a, q, s, b) in enumerate(nodes):
        tr = tm[q, s]
        if tr is None: continue
        w, d, q2 = tr
        if d == 1:
            a2 = LA.d[a][w]
            for (b2, x) in RA.pred[b]: succ[i].append(idx[a2, q2, x, b2])
        else:
            b2 = RA.d[b][w]
            for (a2, x) in LA.pred[a]: succ[i].append(idx[a2, q2, x, b2])
    # closure of N
    bad_n = sum(1 for i in range(len(nodes)) if nN[i] and any(not nN[j] for j in succ[i]))
    # SCCs (Tarjan, iterative) on non-N nodes
    n = len(nodes)
    index = [-1] * n; low = [0] * n; onst = [False] * n; st = []; comp = [-1] * n; c = 0; counter = 0
    for v0 in range(n):
        if nN[v0] or index[v0] >= 0: continue
        work = [(v0, 0)]
        while work:
            v, pi = work.pop()
            if pi == 0:
                index[v] = low[v] = counter; counter += 1; st.append(v); onst[v] = True
            recurse = False
            sv = [u for u in succ[v] if not nN[u]]
            for j in range(pi, len(sv)):
                u = sv[j]
                if index[u] < 0:
                    work.append((v, j + 1)); work.append((u, 0)); recurse = True; break
                elif onst[u]: low[v] = min(low[v], index[u])
            if recurse: continue
            if low[v] == index[v]:
                while True:
                    u = st.pop(); onst[u] = False; comp[u] = c
                    if u == v: break
                c += 1
            if work:
                p, _ = work[-1]; low[p] = min(low[p], low[v])
    size = defaultdict(int)
    for v in range(n):
        if comp[v] >= 0: size[comp[v]] += 1
    selfl = set(v for v in range(n) if not nN[v] and v in succ[v])
    badc = set()
    for v in range(n):
        if mk[v] and (size[comp[v]] > 1 or v in selfl): badc.add(comp[v])
    res = dict(classes=n, kL=LA.k, kR=RA.k, marked=sum(mk), Nopen=bad_n, bad_components=len(badc))
    if verbose:
        print(res)
    if badc and verbose:
        # shortest cycle through a marked node in a bad component
        shown = 0
        for v in range(n):
            if not (mk[v] and comp[v] in badc): continue
            # BFS from v within the component back to v
            par = {v: None}; dq = deque([v]); found = None
            while dq and found is None:
                x = dq.popleft()
                for u in succ[x]:
                    if nN[u] or comp[u] != comp[v]: continue
                    if u == v: found = x; break
                    if u not in par: par[u] = x; dq.append(u)
            if found is None: continue
            path = [found]
            while par[path[-1]] is not None: path.append(par[path[-1]])
            path.reverse()
            print('bad cycle, length', len(path))
            for x in path + [v]:
                a, q, s, b = nodes[x]
                print('   %s%s  L=%s  %s[%d]  R=%s' % ('*' if mk[x] else ' ', '', ''.join(map(str, LA.wit[a])), 'ABCD'[q], s, ''.join(map(str, reversed(RA.wit[b])))), LA.st[a] if len(str(LA.st[a])) < 80 else '', RA.st[b] if len(str(RA.st[b])) < 80 else '')
            shown += 1
            if shown >= maxshow: break
    return res, nodes, succ, nN, mk, comp, badc

class Monoid:
    """Outcome of a sweep that reads the half-tape from the head outward, as a function of its entering phase.
    trans[phase][x] = next phase or an outcome string; blank = outcome per phase at the blank end.
    Reading is far->near, so a new cell is prepended to the sweep's reading order."""
    def __init__(self, phases, trans, blank):
        self.phases = phases; self.trans = trans; self.blank = blank; self.init = ('b',)
    def step(self, s, x):
        if s[0] == 'b':
            if x == 0: return s
            old = dict(self.blank)
        else:
            old = dict(zip(self.phases, s[1]))
        new = []
        for p in self.phases:
            t = self.trans[p][x]
            new.append(old[t] if t in old else t)
        return ('f', tuple(new))

class NoFactor:
    """Whether a factor (tuple) has occurred in the cells read since the first nonblank; with the last len-1 cells."""
    def __init__(self, f): self.f = tuple(f); self.init = ('b',)
    def step(self, s, x):
        if s[0] == 'b':
            if x == 0: return s
            w = (x,); return ('s', w[-(len(self.f) - 1):] if len(self.f) > 1 else (), w == self.f)
        w = s[1] + (x,)
        hit = s[2] or w[-len(self.f):] == self.f
        return ('s', w[-(len(self.f) - 1):] if len(self.f) > 1 else (), hit)
