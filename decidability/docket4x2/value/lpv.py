"""Weights for the weight-first measure of V' (ExtentLex / Extent with vw) by linear programming.

With the classes and K fixed, the table's outcomes (a least fixpoint of the abstract cell
process that never reads a weight bound) and the call graph are fixed; what the weights change
is the bounds and the measure. Everything is linear in the weights:

  D(k, o) >= hw + sum of D(sub-visit outcomes) + cut     each derivation of o at key k
  D(k, o) >= mu(the word past the full key)               blank keys (simulated)
  D(k, o) >= mu(w past o) - mu(p past k)                  short words simulated (sim)
  Z(k, n) >= hw ; Z(k, n') >= Z(k, n) + D(sub outcome)    the weight of the word below at node n
                                                          of key k's cell process, against k's
  mu(a1) - mf(k) + Z(k, n) <= -1 (growth so far >= 1) or <= 0 (no growth, or an exact child
                                                          shorter than k)      inside k's
                                                          component of the call graph

A feasible point is a post-fixpoint of the bounds, so the least one (what lexcert computes) is
finite and no larger, and every same-component edge then falls in (weight, ext * B + pot).
Weights are integers in 0..WMAX (MILP), wt[0][0] = 0.

lpv.py SPEC SIDE K SIM FAMILY      FAMILY: dfa3 | tail | tail1 (times the near cell of the rest) |
                                   tail2 (the two near cells) | runsRF,RN,C (times run classes)
Environment: OFF=q|k adds a real constant per state or per full key to the weight (a relaxation:
ExtentLex has none, so a solution is reported, not rechecked); WCONT=1 real weights of any scale;
WSUM=s the weights sum to at least s; FIXW='{(l, x): w}' pins weights; SKIP=sim|meas drops a
group of rows (debugging). runlpv.sh sweeps targets.txt; lpv-run1.tsv (integer weights) and
lpv-run2.tsv (OFF=k WCONT=1) are the sweeps of ../../targets/4x2-value.md section 6.
"""
import os, sys, itertools, collections
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
sys.path.insert(0, os.path.join(HERE, '..', 'twoseg'))
import extcert as E
import lexcert as LX
from walkabs import mirror
from cg import load_dfa
from gramw import product as gproduct
WMAX = 6
FIX = eval(os.environ['FIXW']) if os.environ.get('FIXW') else None
SKIP = os.environ.get('SKIP', '')
OFF = os.environ.get('OFF', '')       # 'q': a constant per state in the weight; 'k': per key
WCONT = bool(os.environ.get('WCONT'))  # weights real, unbounded in scale


def family(spec, side, fam):
    rows, tl = load_dfa(spec, side) or ([[0, 1], [1, 1]], {0, 1})
    tl = set(tl) | {0}
    if fam == 'dfa3':
        return ((0, 2), (1, 2), (1, 2)), frozenset({0, 1, 2})
    if fam == 'tail':
        return tuple(tuple(r) for r in rows), frozenset(tl)
    if fam in ('tail1', 'tail2'):
        dfa, R, order = gproduct(rows, tl, 2 if fam == 'tail1' else 3)
        return dfa, R
    if fam.startswith('runs'):
        from runs import runs_dfa2
        from prod import product
        rf, rn, c = map(int, fam[4:].split(','))
        C, _ = runs_dfa2(rf, rn, c)
        dfa, Rp, st = product(rows, tl, C)
        return dfa, frozenset(Rp) | {0}
    raise ValueError(fam)


class LP:
    def __init__(self):
        self.nv = 0
        self.names = {}
        self.rows = []      # (coef dict, lo, hi)
        self.integ = []
        self.bounds = []

    def var(self, name, lo=-np.inf, hi=np.inf, integer=False):
        if name not in self.names:
            self.names[name] = self.nv
            self.nv += 1
            self.integ.append(1 if integer else 0)
            self.bounds.append((lo, hi))
        return self.names[name]

    def ge(self, lhs, rhs_const=0.0):
        """sum lhs >= rhs_const; lhs a dict var -> coef"""
        self.rows.append((dict(lhs), rhs_const, np.inf))

    def le(self, lhs, rhs_const=0.0):
        self.rows.append((dict(lhs), -np.inf, rhs_const))

    def solve(self, obj=None):
        A = lil_matrix((len(self.rows), self.nv))
        lo = np.empty(len(self.rows))
        hi = np.empty(len(self.rows))
        for i, (co, l, h) in enumerate(self.rows):
            for v, c in co.items():
                if c:
                    A[i, v] = c
            lo[i], hi[i] = l, h
        c = np.zeros(self.nv)
        if obj:
            for v, w in obj.items():
                c[v] = w
        b = Bounds([b[0] for b in self.bounds], [b[1] for b in self.bounds])
        r = milp(c, constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=np.array(self.integ), bounds=b,
                 options={'time_limit': 120})
        return r


def addto(d, other, s=1.0):
    for k, v in other.items():
        d[k] = d.get(k, 0) + s * v
    return d


def main(spec, side, K, sim, fam, verbose=True):
    dfa, R = family(spec, side, fam)
    d = len(dfa)
    zero = tuple((0, 0) for _ in range(d))
    M = E.Machine(mirror(spec) if side == 'R' else spec, K, dfa=dfa, R=R, strata=True, wt=zero, vw=True, sim=sim)
    try:
        r0 = M.analyze()
    except E.Fail as e:
        r0 = str(e)
    if 'cell graph has a cycle' in r0 or 'does not end' in r0 or 'leaves a word' in r0 or 'misses' in r0:
        return 'table: ' + r0, None
    lp = LP()
    W = {}
    for l in range(d):
        for x in range(2):
            if l == 0 and x == 0:
                continue
            fx = FIX.get((l, x)) if FIX else None
            W[(l, x)] = lp.var(('w', l, x), 0 if fx is None else fx, (1e3 if WCONT else WMAX) if fx is None else fx,
                               not WCONT)

    def mufeat(v, l):
        """the weight of v on top of a word of class l, as a dict var -> coef"""
        f = {}
        for x in reversed(v):
            if (l, x) in W:
                f[W[(l, x)]] = f.get(W[(l, x)], 0) + 1
            l = dfa[l][x]
        return f

    def Dv(k, o):
        return lp.var(('D', k, o))

    T = M.T
    # derivations: P(node, final) for every node of every table key's cell process
    pvars = {}

    def node_finals(n, seen):
        """the final outcomes reachable from node n, adding P constraints; memoized"""
        if n in pvars:
            return pvars[n]
        if n in seen:
            raise E.Fail('cycle')
        seen.add(n)
        q1, x1, a1, G1 = n
        t = T[(q1, x1)]
        fin = set()
        if t is not None:
            w, dr, q2 = t
            if dr == 'R':
                o = (q2, M.cons(w, a1), G1)
                fin.add(o)
                pv = lp.var(('P', n, o))
                lp.ge(addto({pv: 1}, mufeat(((w,) + a1[0])[len(M.cons(w, a1)[0]):], a1[1]), -1), 0)
            else:
                k2 = (q2, a1)
                for o1 in M.S.get(k2, ()):
                    if o1 is None:
                        continue
                    n2 = (o1[0], w, o1[1], M.gadd(G1, o1[2]))
                    for o in node_finals(n2, seen):
                        fin.add(o)
                        pv = lp.var(('P', n, o))
                        lp.ge(addto(addto({pv: 1}, {Dv(k2, o1): -1}), {lp.var(('P', n2, o)): -1}), 0)
        seen.discard(n)
        pvars[n] = fin
        return fin

    for k, outs in M.S.items():
        q, A = k
        if M.isblank(A):
            b = M.base[q]
            if b in ('H', 'E'):
                continue
            r, word = b
            f = M.full(word)
            o = (r, f, min(M.cap, E.ext(word)))
            lp.ge(addto({Dv(k, o): 1}, mufeat(word[len(f[0]):], 0), -1), 0)
            continue
        for x, a0 in M.heads(A):
            hw = {} if A[0] else {W[(a0[1], x)]: -1} if (a0[1], x) in W else {}
            n0 = (q, x, a0, 0)
            for o in node_finals(n0, set()):
                oo = (o[0], o[1], M.wgrow(A, x, a0, o))
                lp.ge(addto(addto({Dv(k, oo): 1}, {lp.var(('P', n0, o)): -1}), hw, -1), 0)
    # simulated short words
    for q, f in (M.fullkeys if 'sim' not in SKIP else []):
        if not M.issim(f) or E.ext(f[0]) == 0:
            continue
        p = f[0]
        b = M.word_visit(q, p)
        if b in (None, 'E', 'H'):
            continue
        r, w = b
        for (q1, A), outs in M.S.items():
            if q1 != q or not M.describes(A, p):
                continue
            # some outcome must cover it: take every candidate (all must then be bounded; the
            # one lexcert picks is any): require it of the first describing outcome
            cands = [o for o in outs if o is not None and o[0] == r and M.describes(o[1], w) and
                     (o[2] >= M.cap or E.ext(w) <= E.ext(p) + o[2])]
            if cands:
                o = cands[0]
                lp.ge(addto(addto({Dv((q1, A), o): 1}, mufeat(w[len(o[1][0]):], 0), -1), mufeat(p[len(A[0]):], 0)), 0)
    # the measure: components of the call graph over the full keys of tails
    vkeys = [k for k in M.fullkeys if not M.issim(k[1])]
    vset = set(vkeys)
    edges = collections.defaultdict(list)   # k -> (node, f2)
    for k in vkeys:
        q, f = k
        todo = [(q, x, a0, 0) for x, a0 in M.heads(f)]
        done = set()
        while todo:
            n = todo.pop()
            if n in done:
                continue
            done.add(n)
            q1, x1, a1, G1 = n
            t = T[(q1, x1)]
            if t is None or t[1] == 'R':
                continue
            w, _, q2 = t
            for f2 in M.refine(a1):
                if M.issim(f2):
                    continue
                edges[k].append((n, (q2, f2)))
            for o1 in M.S.get((q2, a1), ()):
                if o1 is None:
                    continue
                todo.append((o1[0], w, o1[1], M.gadd(G1, o1[2])))
    comp = {}
    for i, c in enumerate(E.tarjan(vkeys, lambda v: [e[1] for e in edges[v] if e[1] in vset]) if hasattr(E, 'tarjan') else LX.tarjan(vkeys, lambda v: [e[1] for e in edges[v] if e[1] in vset])):
        for v in c:
            comp[v] = i
    ncons = 0
    for k in (vkeys if 'meas' not in SKIP else []):
        q, f = k
        mf = mufeat(f[0], f[1])
        # Z(k, n)
        Z = {}
        for x, a0 in M.heads(f):
            n0 = (q, x, a0, 0)
            z = lp.var(('Z', k, n0))
            hw = {} if f[0] else {W[(a0[1], x)]: -1} if (a0[1], x) in W else {}
            lp.ge(addto({z: 1}, hw, -1), 0)
        todo = [(q, x, a0, 0) for x, a0 in M.heads(f)]
        done = set()
        while todo:
            n = todo.pop()
            if n in done:
                continue
            done.add(n)
            q1, x1, a1, G1 = n
            t = T[(q1, x1)]
            if t is None or t[1] == 'R':
                continue
            w, _, q2 = t
            zn = lp.var(('Z', k, n))
            for f2 in M.refine(a1):
                if M.issim(f2):
                    continue
                k2 = (q2, f2)
                if k2 not in comp or comp[k2] != comp[k]:
                    continue
                # the growth the ext * B + pot measure has to pay on this edge (lexcert's cands)
                cands = []
                if G1 < M.cap:
                    cands.append(G1)
                if f2[1] == 0:
                    cands.append(E.ext(f2[0]) - M.lo(f) + 1)
                geff = min(cands) if cands else None
                co = addto(addto({zn: 1}, mufeat(a1[0], a1[1])), mf, -1)
                if OFF:
                    ck = lp.var(('c', k if OFF == 'k' else k[0]), -1e4, 1e4)
                    c2 = lp.var(('c', k2 if OFF == 'k' else k2[0]), -1e4, 1e4)
                    co = addto(addto(co, {c2: 1}), {ck: -1})
                y = lp.var(('y', k, n, k2), 0, 1, True)
                # delta + y <= 0: y = 1 the weight falls, y = 0 it is kept
                lp.le(addto(dict(co), {y: 1}), 0.0)
                nk = len(vkeys)
                P = nk * (M.cap + 1) + 1
                BIG = P + M.cap + nk + 4
                psi_k = lp.var(('psi', k), 0, nk, True)
                psi_2 = lp.var(('psi', k2), 0, nk, True)
                # kept (y = 0): the second stratum psi does not rise, and falls (s = 1) on an edge of
                # unbounded growth; on a level (s = 0) phi pays the growth (ext * B + pot)
                if geff is None:
                    lp.ge(addto({psi_k: 1, y: BIG}, {psi_2: -1}), 1.0)
                else:
                    sv = lp.var(('s', k, n, k2), 0, 1, True)
                    lp.ge(addto({psi_k: 1, y: BIG, sv: -1}, {psi_2: -1}), 0.0)
                    lp.ge(addto({lp.var(('phi', k), 0, P): 1, y: BIG, sv: BIG}, {lp.var(('phi', k2), 0, P): -1}),
                          geff - 1 + 1.0 / (nk + 1))
                ncons += 1
            for o1 in M.S.get((q2, a1), ()):
                if o1 is None:
                    continue
                n2 = (o1[0], w, o1[1], M.gadd(G1, o1[2]))
                lp.ge(addto(addto({lp.var(('Z', k, n2)): 1}, {zn: -1}), {Dv((q2, a1), o1): -1}), 0)
                todo.append(n2)
    if verbose:
        print('vars', lp.nv, 'rows', len(lp.rows), 'measure rows', ncons, 'keys', len(M.S), 'vkeys', len(vkeys),
              'components', len(set(comp.values())))
    if os.environ.get('WSUM'):
        lp.ge({v: 1.0 for v in W.values()}, float(os.environ['WSUM']))
    obj = {v: 1.0 for v in W.values()}
    r = lp.solve(obj)
    if r.status != 0 or r.x is None:
        return 'lp: none (%s)' % r.message, None
    if OFF or WCONT:
        cs = {n[1]: r.x[v] for n, v in lp.names.items() if n[0] == 'c' and abs(r.x[v]) > 1e-9}
        ws = {lx: round(r.x[v], 3) for lx, v in W.items() if r.x[v] > 1e-9}
        return 'lp: weights (real or offset; no lexcert) %s offsets %d %s' % (ws, len(cs), list(cs.items())[:6]), None
    wt = [[0, 0] for _ in range(d)]
    for (l, x), v in W.items():
        wt[l][x] = int(round(r.x[v]))
    wt = tuple(tuple(row) for row in wt)
    return 'lp: weights', (dfa, R, wt)


if __name__ == '__main__':
    spec, side, K, sim, fam = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    msg, res = main(spec, side, K, sim, fam)
    print(msg)
    if res:
        dfa, R, wt = res
        print('wt', wt)
        E.CLIP = 10 ** 6
        M = LX.Machine(mirror(spec) if side == 'R' else spec, K, dfa=dfa, R=R, wt=wt, sim=sim)
        try:
            print('lexcert:', M.analyze())
        except E.Fail as e:
            print('lexcert:', e)
