"""Two-segment table probe: abstract words (p, t, l) = p . m . d, m of class t in a reverse
automaton T for the touched region (class 0 = empty region only), d of class l in the tail DFA D.
Only the table (least fixpoint) and its growth bounds; no measure yet."""
import sys, os, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from walkabs import table, mirror, left_forever
from sim import visit as rvisit, mach, wordsR, s
SS = 'ABCDEFGH'
def ext(p):
    k = len(p)
    while k and p[k-1] == 0: k -= 1
    return k
class Fail(Exception): pass
class Seg:
    def __init__(self, spec, side, K, D, R, T, cap=8, sim=None, n=2):
        self.sp = mirror(spec) if side == 'R' else spec
        self.TM, self.m = table(self.sp)
        self.K, self.D, self.R, self.T, self.cap, self.n = K, D, set(R), T, cap, n
        self.sim = K if sim is None else sim
        self.lent = sorted({a[2] for a in self.TM.values() if a and a[1] == 'L'})
        self.VM = mach(spec, side)
        self.S = {}; self.deps = {}; self.work = []
    # words
    def clsD(self, v, l=0):
        for x in reversed(v): l = self.D[l][x]
        return l
    def clsT(self, v, t=0):
        for x in reversed(v): t = self.T[t][x]
        return t
    def full_exact(self, q):
        q = tuple(q[:ext(q)])
        if len(q) <= self.K: return (q, 0, 0)
        return (q[:self.K], self.clsT(q[self.K:]), 0)
    def cons(self, w, a):
        p, t, l = a
        q = (w,) + p
        if t == 0 and l == 0: return self.full_exact(q)
        if len(q) <= self.K: return (q, t, l)
        return (q[:self.K], self.clsT(q[self.K:], t), l)
    def heads(self, a):
        p, t, l = a
        if p: return [(p[0], (p[1:], t, l))]
        if t != 0:
            return [(x, ((), t2, l)) for t2 in range(len(self.T)) for x in range(self.n) if self.T[t2][x] == t]
        if l == 0: return [(0, ((), 0, 0))]
        return [(x, ((), 0, l2)) for l2 in range(len(self.D)) for x in range(self.n) if self.D[l2][x] == l]
    def isexact(self, a): return a[1] == 0 and a[2] == 0
    def isblank(self, a): return self.isexact(a) and ext(a[0]) == 0
    def issim(self, a): return self.isexact(a) and ext(a[0]) <= self.sim
    # table
    def key(self, k):
        if k not in self.S:
            self.S[k] = set(); self.deps[k] = set(); self.work.append(k)
        return self.S[k]
    def proc(self, q, x, a, G, reader, memo, stack):
        st = (q, x, a, G)
        if st in memo: return memo[st]
        if st in stack: raise Fail('cell graph cycle')
        stack.add(st)
        t = self.TM[(q, x)]
        res = set()
        if t is None: res.add(None)
        else:
            w, dr, q2 = t
            if dr == 'R': res.add((q2, self.cons(w, a), G))
            else:
                k2 = (q2, a)
                outs = self.key(k2); self.deps[k2].add(reader)
                for o in list(outs):
                    if o is None: res.add(None); continue
                    res |= self.proc(o[0], w, o[1], min(self.cap, G + o[2]), reader, memo, stack)
        stack.discard(st); memo[st] = res
        return res
    def wgrow(self, A, x, a0, o):
        r, A2, G = o
        if self.isexact(A) and self.isexact(A2):
            return min(self.cap, max(0, ext(A2[0]) - ext(A[0])))
        return min(self.cap, G + (1 if x == 0 and self.isblank(a0) else 0))
    def evaluate(self, k):
        q, A = k
        if self.issim(A):
            r, w, mx = rvisit(self.VM, q, A[0])
            if r == 'H': return {None}
            if r == 'E': return set()
            if not isinstance(r, int): raise Fail('simulated visit does not end')
            return {(r, self.full_exact(w), min(self.cap, max(0, ext(w) - ext(A[0]))))}
        new = set()
        for x, a0 in self.heads(A):
            for o in self.proc(q, x, a0, 0, k, {}, set()):
                new.add(None if o is None else (o[0], o[1], self.wgrow(A, x, a0, o)))
        return new
    def fixpoint(self, roots, limit=200000):
        for k in roots: self.key(k)
        while self.work:
            if len(self.S) > limit: raise Fail('table too big')
            k = self.work.pop()
            ch = False
            for o in self.evaluate(k):
                if o not in self.S[k]: self.S[k].add(o); ch = True
            if ch:
                for k2 in self.deps[k]: self.work.append(k2)
    def allref(self, d, p, l):
        if d == 0: return [(p, 0, l)]
        out = []
        for y in range(self.n):
            for l2 in range(len(self.D)):
                if self.D[l2][y] == l:
                    if l2 == 0: out.append((p + (y,), 0, 0))
                    else: out += self.allref(d - 1, p + (y,), l2)
        return out
    def roots(self):
        return [(q, f) for q in self.lent for l in sorted(self.R - {0}) for f in self.allref(self.K, (), l)]
def Twin(j):
    """deep-end window of j cells: states = ('s', cells read from the far end) while fewer than j,
    then ('L', window), which reading more cells keeps"""
    states = [('s', ())]; idx = {states[0]: 0}; rows = []
    i = 0
    while i < len(states):
        kind, st = states[i]; row = []
        for x in (0, 1):
            if kind == 's': nst = ('s', st + (x,)) if len(st) < j else ('L', st)
            else: nst = (kind, st)
            if nst not in idx: idx[nst] = len(states); states.append(nst)
            row.append(idx[nst])
        rows.append(tuple(row)); i += 1
    return tuple(rows), states
if __name__ == '__main__':
    spec, side, K = sys.argv[1], sys.argv[2], int(sys.argv[3])
    D = eval(sys.argv[4]); R = eval(sys.argv[5]); Tspec = sys.argv[6]
    if Tspec.startswith('win'): T, names = Twin(int(Tspec[3:]))
    else: T = eval(Tspec); names = None
    M = Seg(spec, side, K, D, R, T)
    try:
        M.fixpoint(M.roots())
        print('table closed:', len(M.S), 'keys')
    except Fail as e:
        print('FAIL', e, len(M.S))
    g = collections.Counter()
    for k, outs in M.S.items():
        mg = max([o[2] for o in outs if o] + [-1])
        g[(SS[k[0]], mg)] += 1
    print(sorted(g.items()))
