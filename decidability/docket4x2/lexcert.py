#!/usr/bin/env python3
"""The extent family with a second stratification (lean/Utmost/ExtentLex.lean): analysis,
search and certificates.

Notes: ../targets/4x2-rounds.md. Everything is extcert.py's (the classes, the table, the blank
word's visits, the simulated short words, the walk) except V', the check that visits on tails
end. There the measure of a visit on a tail is lexicographic in four parts:

  stratum   the components of the call graph; an edge on which the weight of the word may rise
            (its bound is none or positive) goes to a lower one
  weight    the word's (muW, with the certificate's classes and weights); an edge on which it
            falls (bound at most -1) is free inside a stratum
  stratum2  the components of the graph of the edges that keep the weight (bound 0) inside a
            stratum; an edge of unbounded growth among them goes to a lower one
  ext*B+pot as in extcert, on the edges that keep the stratum, the weight and the stratum2

extcert's V' with vw is this with stratum2 constant, so every vw row of extcert passes here.
The edge an extent certificate cannot take is a sub-visit after unbounded growth on a word no
heavier, inside a cycle that loses weight on another edge: a rounds bouncer or a nested
counter, where the visit on 1 X visits X, which grows by a count, and then what that left.

python3 lexcert.py SPEC SIDE K DFA WT [SIM]      one verdict (DFA and WT as Python literals,
                                                 or 'dfa2', 'dfa3', 'ones', 'zeros')
python3 lexcert.py --search FILE [PROCS] > out   every side of FILE (machine, side per line):
                                                 DFA3 with the 0/1 pattern weights, K 3 and 5
python3 lexcert.py --emit FILE LEANROOT [BUDGET] Lean modules Generated/ExtentLex/Part<i>.lean
                                                 from a pass list (extcert's 8 columns)
python3 lexcert.py --proved FILE LEANROOT        the theorems of the emitted parts, as rows for
                                                 enum emit ... proved= (after --emit)

DFA3 has three classes: the blank word, a word that starts with 0, one that starts with 1, so
its weights are the counts of the patterns x$, x0 and x1 (a cell and the one below it).
"""
import sys, os, itertools, signal, time
import extcert as E
from extcert import Fail, ext, dadd
from walkabs import mirror

DFA3 = ((0, 2), (1, 2), (1, 2))
DOWN, EQ, UP = 0, 1, 2


def tarjan(nodes, succ):
    """strongly connected components, sinks first"""
    index = {}; low = {}; onst = set(); st = []; comps = []; cnt = [0]
    for s0 in nodes:
        if s0 in index: continue
        index[s0] = low[s0] = cnt[0]; cnt[0] += 1; st.append(s0); onst.add(s0)
        work = [(s0, iter(succ(s0)))]
        while work:
            u, it = work[-1]
            v = next(it, None)
            if v is not None:
                if v not in index:
                    index[v] = low[v] = cnt[0]; cnt[0] += 1; st.append(v); onst.add(v)
                    work.append((v, iter(succ(v))))
                elif v in onst: low[u] = min(low[u], index[v])
                continue
            work.pop()
            if work: low[work[-1][0]] = min(low[work[-1][0]], low[u])
            if low[u] == index[u]:
                comp = []
                while True:
                    y = st.pop(); onst.discard(y); comp.append(y)
                    if y == u: break
                comps.append(comp)
    return comps


class Machine(E.Machine):
    """extcert.Machine with V' measured by (stratum, weight, stratum2, ext * B + pot)"""

    def __init__(self, spec, K, dfa=E.DFA2, R=None, wt='ones', sim=0, **kw):
        super().__init__(spec, K, dfa=dfa, R=R, strata=True, wt=wt, vw=True, sim=sim, **kw)

    def potential(self):
        K, cap = self.K, self.cap
        fullset = set(self.fullkeys)
        B = len(self.fullkeys) + 1
        edges = {}
        vkeys = [k for k in self.fullkeys if not self.issim(k[1])]
        for k in vkeys:
            q, f = k
            out = {}
            mf = self.mu(f[0], f[1])
            todo = [(q, x, a0, 0, 0 if f[0] else -self.wt[a0[1]][x]) for x, a0 in self.heads(f)]
            done = set()
            while todo:
                st = todo.pop()
                if st in done: continue
                done.add(st); q1, x1, a1, g1, D1 = st
                t = self.T[(q1, x1)]
                if t is None or t[1] == 'R': continue
                w, _, q2 = t
                # a bound on the weight of the word below against the visit's word (Lean's wdl)
                delta = None if D1 is None else self.mu(a1[0], a1[1]) - mf + D1
                for f2 in self.refine(a1):
                    if self.issim(f2): continue
                    cands = []
                    if g1 < cap: cands.append((g1 - 1) * B + 1)
                    if f2[1] == 0: cands.append((ext(f2[0]) - self.lo(f)) * B + 1)
                    wt = min(cands) if cands else None
                    if delta is not None and delta < 0: e = (DOWN, None)
                    elif delta is None or delta > 0: e = (UP, None)
                    else: e = (EQ, wt)
                    k2 = (q2, f2)
                    assert k2 in fullset
                    if k2 not in out: out[k2] = e
                    else:   # every edge must hold: keep the worst
                        o = out[k2]
                        if e[0] > o[0]: out[k2] = e
                        elif e[0] == o[0] == EQ and o[1] is not None and (e[1] is None or e[1] > o[1]):
                            out[k2] = e
                for o in self.S[(q2, a1)]:
                    if o is None: continue
                    todo.append((o[0], w, o[1], self.gadd(g1, o[2]), dadd(D1, self.D[((q2, a1), o)])))
            edges[k] = out
        # the stratum, over every edge; an edge where the weight may rise goes down one
        r1 = {}
        for comp in tarjan(vkeys, lambda v: list(edges[v])):
            cs = set(comp); r = 0
            for v in comp:
                for w2, (c, wt) in edges[v].items():
                    if w2 in cs:
                        if c == UP: raise Fail("V' fails: the weight may rise on a cycle")
                    else: r = max(r, r1[w2] + (1 if c == UP else 0))
            for v in comp: r1[v] = r

        # the second stratum, over the edges that keep the weight and the stratum
        def succ2(v):
            return [w2 for w2, (c, wt) in edges[v].items() if c == EQ and r1[w2] == r1[v]]
        r2 = {}; pot = {}
        for comp in tarjan(vkeys, succ2):
            cs = set(comp); r = 0
            for v in comp:
                for w2 in succ2(v):
                    wt = edges[v][w2][1]
                    if w2 in cs:
                        if wt is None:
                            raise Fail("V' fails: a sub-visit after unbounded growth with the weight kept")
                    else: r = max(r, r2[w2] + (1 if wt is None else 0))
            for v in comp: r2[v] = r
            for v in comp:
                pot[v] = max([pot[w2] + edges[v][w2][1] for w2 in succ2(v)
                              if w2 not in cs and r2[w2] == r] + [0])
            for it in range(len(comp) + 1):
                ch = False
                for v in comp:
                    for w2 in succ2(v):
                        if w2 in cs and pot[w2] + edges[v][w2][1] > pot[v]:
                            pot[v] = pot[w2] + edges[v][w2][1]; ch = True
                if not ch: break
            if ch: raise Fail("V' fails: a call cycle without net descent")
        # what ExtentLex.edgeOK2 checks
        for k in vkeys:
            for k2, (c, wt) in edges[k].items():
                if c == UP: assert r1[k2] < r1[k]
                elif c == DOWN: assert r1[k2] <= r1[k]
                else:
                    assert r1[k2] < r1[k] or (r1[k2] == r1[k] and (
                        r2[k2] < r2[k] or (r2[k2] == r2[k] and pot[k] >= pot[k2] + wt)))
        self.B, self.pot, self.rank, self.rank2 = B, pot, r1, r2
        self.nedges = sum(len(e) for e in edges.values())


def analyze(spec, K, dfa=E.DFA2, R=None, wt='ones', sim=0):
    M = Machine(spec, K, dfa=dfa, R=R, wt=wt, sim=sim)
    try:
        return M.analyze(), M
    except Fail as e:
        return str(e), M


def pattern_weights():
    """the nonzero 0/1 weights of DFA3: x on top of a rest of class l, for the patterns
    1$, 00, 10, 01, 11 (a blank on the blank word weighs nothing)"""
    pats = [(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)]
    for co in itertools.product((0, 1), repeat=5):
        if not any(co): continue
        w = [[0, 0], [0, 0], [0, 0]]
        for (l, x), c in zip(pats, co): w[l][x] = c
        yield tuple(tuple(r) for r in w)


def _alarm(*a): raise TimeoutError


def search(row, Ks=(3, 5), limit=6):
    """the first DFA3 pattern weight that passes, at K 3 then 5, the short words simulated
    up to min(K, 3) and then not at all: a pass row (extcert's 8 columns) or FAIL"""
    spec, side = row
    sp = mirror(spec) if side == 'R' else spec
    signal.signal(signal.SIGALRM, _alarm)
    seen = {}; t0 = time.time()
    for K in Ks:
        for wt in pattern_weights():
            for sim in (min(K, 3), 0):
                signal.alarm(limit)
                try: r, M = analyze(sp, K, dfa=DFA3, wt=wt, sim=sim)
                except TimeoutError: r = 'timeout'
                finally: signal.alarm(0)
                if r == 'pass':
                    return 'PASS\t' + '\t'.join([spec, side, str(K), repr(DFA3).replace(' ', ''), 'all',
                                                 repr(wt).replace(' ', ''), 'vw', str(sim) if sim else '-'])
                seen[r[:50]] = seen.get(r[:50], 0) + 1
                if 'short word' not in r and 'simulated' not in r: break
    return 'FAIL\t%s\t%s\t%.0f\t%r' % (spec, side, time.time() - t0, seen)


# ---- Lean ----
def lean_entry(spec, side, K, name, dfa=E.DFA2, R=None, wt='ones', sim=0):
    from walkcert import lean_tm
    r, M = analyze(mirror(spec) if side == 'R' else spec, K, dfa, R, wt=wt, sim=sim)
    assert r == 'pass', (spec, side, K, r)
    m, nc = M.m, max(2, M.d)
    w = lambda p: '[' + ', '.join(map(str, p)) + ']'
    aw = lambda a: f'({w(a[0])}, {a[1]})'
    rk2 = sorted((E.acode(q, a, m, nc), f'({q}, {aw(a)}, {v})') for (q, a), v in M.rank2.items() if v)
    t = E.lean_bt(rk2, 2)
    cert = [f'def {name}_cert : ExtentLex.Cert {m} 2 where', f'  base := {name}_base',
            '  rk2 := ' + t[0]] + t[1:]
    return '\n\n'.join([
        lean_tm(spec, name), E.lean_cert(M, side, name + '_base'), '\n'.join(cert),
        f'theorem {name}_check : ExtentLex.check {name} {name}_cert = true := by decide +kernel',
        f'theorem {name}_decided : MachineDecidedBy {name} (ExtentLex.decide {name} {name}_cert {name}_check) :=\n'
        f'  ExtentLex.decided {name}_check']) + '\n'


def pass_rows(path):
    rows = []
    for line in open(path):
        if line.startswith('#') or line.startswith('machine') or not line.strip(): continue
        spec, side, K, dfa, R, wt, vw, sim = E.parse_row(line.rstrip('\n').split('\t'))
        rows.append((spec, side, K, dfa, R, wt if wt is not None else 'ones', sim))
    return rows


HEADER = ['set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '']


def groups_of(entries, budget):
    groups, cur, size = [], [], 0
    for i, e in enumerate(entries):
        if cur and size + len(e) > budget:
            groups.append(cur); cur, size = [], 0
        cur.append(i); size += len(e)
    if cur: groups.append(cur)
    return groups


def emit(path, root, budget=400000):
    rows = pass_rows(path)
    d = os.path.join(root, 'Generated', 'ExtentLex')
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(d): os.remove(os.path.join(d, f))
    entries = [lean_entry(spec, side, K, f'l{i + 1}', dfa, R, wt, sim)
               for i, (spec, side, K, dfa, R, wt, sim) in enumerate(rows)]
    parts = []
    for j, g in enumerate(groups_of(entries, budget)):
        part = f'Part{j}'
        parts.append((part, g))
        doc = (f'Emitted by `decidability/docket4x2/lexcert.py --emit` from rows {g[0] + 1} to '
               f'{g[-1] + 1} of `decidability/data/{os.path.basename(path)}`:\n'
               'the extent family with a second stratification (`Utmost/ExtentLex.lean`) decides '
               'each machine, its certificate checked in the kernel.')
        body = '\n'.join(['import Utmost.ExtentLex', '', '/-!', doc, '-/', ''] + HEADER +
                         [f'namespace Generated.ExtentLex.{part}', '', 'open Utmost', '']
                         + [entries[i] for i in g] + [f'end Generated.ExtentLex.{part}']) + '\n'
        open(os.path.join(d, part + '.lean'), 'w').write(body)
    open(os.path.join(root, 'Generated', 'ExtentLex.lean'), 'w').write(
        ''.join(f'import Generated.ExtentLex.{p}\n' for p, _ in parts) +
        f'\n/-! The {len(rows)} sides of `decidability/data/{os.path.basename(path)}`, decided '
        'by the extent family with a second stratification. -/\n')
    print(f'{len(rows)} sides in {len(parts)} parts', file=sys.stderr)
    return rows, parts


def proved(path, root, budget=400000):
    """rows for enum emit ... proved=: the machine, the decider, the theorem, the module; one
    side per machine (the first in the pass list)"""
    rows = pass_rows(path)
    entries = [lean_entry(spec, side, K, f'l{i + 1}', dfa, R, wt, sim)
               for i, (spec, side, K, dfa, R, wt, sim) in enumerate(rows)]
    seen = set()
    for j, g in enumerate(groups_of(entries, budget)):
        ns = f'Generated.ExtentLex.Part{j}'
        for i in g:
            spec = rows[i][0]
            if spec in seen: continue
            seen.add(spec)
            x = f'{ns}.l{i + 1}'
            print(f'{spec}\tUtmost.ExtentLex.decide {x} {x}_cert {x}_check\t{x}_decided\t{ns}')


def parse_lit(s, names):
    return names[s] if s in names else eval(s)


if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--search':
        from multiprocessing import Pool
        rows = [tuple(l.split()[:2]) for l in open(args[1])
                if l.strip() and '_' in l.split()[0] and not l.startswith('#')]
        with Pool(int(args[2]) if len(args) > 2 else 4) as pool:
            for line in pool.imap_unordered(search, rows, chunksize=1):
                print(line, flush=True)
    elif args and args[0] == '--emit':
        emit(args[1], args[2], int(args[3]) if len(args) > 3 else 400000)
    elif args and args[0] == '--proved':
        proved(args[1], args[2])
    else:
        spec, side, K = args[0], args[1], int(args[2])
        dfa = parse_lit(args[3], {'dfa2': E.DFA2, 'dfa3': DFA3}) if len(args) > 3 else E.DFA2
        wt = parse_lit(args[4], {'ones': 'ones', 'zeros': 'zeros', 'ext': 'ext'}) if len(args) > 4 else 'ones'
        sim = int(args[5]) if len(args) > 5 else 0
        r, M = analyze(mirror(spec) if side == 'R' else spec, K, dfa, None, wt=wt, sim=sim)
        print(r, 'cost=%d' % M.cost if r == 'pass' else '')
