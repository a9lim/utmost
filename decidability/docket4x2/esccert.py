"""extcert with call edges into keys whose table outcomes are empty exempt from V' (prototype)"""
import sys, time, signal
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-aa5d68b2aeb410e25/decidability/docket4x2')
import extcert as E
import tailcert as TC
from walkabs import mirror
E.STEPS = 20000

class EM(E.Machine):
    exempt = True
    def isempty(self, k):
        if k not in self.S:
            self.key(k); self.fixpoint()
        return not self.S[k]
    def potential(self):
        S = self.S
        if self.exempt:
            orig_refine = self.refine
            # wrap: drop refinements whose key has no outcomes (the visits on them never come back)
            self.nexempt = 0
            def refine2(a, _orig=orig_refine):
                return _orig(a)
            # patch S lookups inside potential: an edge into (q2, f2) with S empty is dropped
            orig_fk = self.fullkeys
        return self._potential()
    def _potential(self):
        # copy of extcert.Machine.potential with the exemption
        K, cap = self.K, self.cap
        fullset = set(self.fullkeys)
        B = len(self.fullkeys) + 1
        edges = {}
        vw = self.vw
        vkeys = [k for k in self.fullkeys if not self.issim(k[1])]
        self.empty = set()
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
                    if self.exempt and self.isempty((q2, f2)):
                        self.empty.add((q2, f2)); continue
                    cands = []
                    if g1 < cap: cands.append((g1 - 1) * B + 1)
                    if f2[1] == 0: cands.append((E.ext(f2[0]) - self.lo(f)) * B + 1)
                    k2 = (q2, f2)
                    wt = min(cands) if cands else None
                    if vw:
                        if delta is not None and delta < 0: wt = float('-inf')
                        elif delta is None or delta > 0: wt = None
                    if k2 not in out: out[k2] = wt
                    elif out[k2] is not None and (wt is None or wt > out[k2]): out[k2] = wt
                for o in self.S[(q2, a1)]:
                    if o is None: continue
                    todo.append((o[0], w, o[1], self.gadd(g1, o[2]),
                                 E.dadd(D1, self.D[((q2, a1), o)]) if vw else 0))
            edges[k] = out
        for k in vkeys:
            for k2 in list(edges[k]):
                if k2 not in edges: edges[k2] = {}
        pot = {k: 0 for k in edges}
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
        for v in list(edges):
            if v not in index: strong(v)
        rank = {}
        for comp in comps:
            cs = set(comp); r = 0
            for v in comp:
                for w2, wt in edges[v].items():
                    if wt is None and (w2 in cs or not self.strata):
                        raise E.Fail("V' fails: a sub-visit after unbounded growth on a + word")
                    if w2 not in cs:
                        r = max(r, rank[w2] + (1 if wt is None else 0))
            for v in comp: rank[v] = r
            for v in comp:
                pot[v] = max([pot[w2] + wt for w2, wt in edges[v].items() if w2 not in cs and rank[w2] == r] + [0])
            for it in range(len(comp) + 1):
                ch = False
                for v in comp:
                    for w2, wt in edges[v].items():
                        if w2 in cs and pot[w2] + wt > pot[v]:
                            pot[v] = pot[w2] + wt; ch = True
                if not ch: break
            if ch:
                self.badcomp = [(v, {w2: wt for w2, wt in edges[v].items() if w2 in cs}) for v in comp]
                raise E.Fail("V' fails: a call cycle without net descent")
        self.B, self.pot, self.rank = B, pot, rank

def run(spec, side, K, dfa, R, sim, wt=None, exempt=True):
    sp = mirror(spec) if side == 'R' else spec
    M = EM(sp, K, dfa=dfa, R=R, strata=True, sim=sim, wt=wt, vw=wt is not None)
    M.exempt = exempt
    try: return M.analyze(), M
    except E.Fail as e: return str(e), M

def _alarm(*a): raise TimeoutError
if __name__ == '__main__':
    signal.signal(signal.SIGALRM, _alarm)
    for line in open(sys.argv[1]):
        spec, side = line.split()[:2]
        t0 = time.time()
        got = TC.tail_dfa(spec, side)
        if got is None: print(spec, side, 'no tail DFA', flush=True); continue
        dfa, R, L, d = got
        res = []
        for K, sim in [(5, 5), (7, 7), (9, 9)]:
            for ex in (False, True):
                signal.alarm(40)
                try: r, M = run(spec, side, K, dfa, R, sim, exempt=ex)
                except TimeoutError: r, M = 'timeout', None
                finally: signal.alarm(0)
                res.append('K%d%s: %s%s' % (K, 'x' if ex else '', r[:50], (' empty=%d' % len(M.empty)) if ex and M is not None and hasattr(M, 'empty') else ''))
        print(spec, side, len(dfa), ' | '.join(res), '%.0fs' % (time.time() - t0), flush=True)
