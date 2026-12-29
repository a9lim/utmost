"""The extent family with keys whose visits never come back (`lean/Utmost/ExtentEsc.lean`).

The table of `extcert` covers every visit that comes back or halts, by induction on that
visit's length and whatever the measure, so a key of the table with no outcomes describes
only words whose visits never come back and never halt. V' (`potential`) lets a call edge
into such a key through without a measure, and the decider stops at the start of a visit
on a word whose full key is one of them. Machines that push a word ahead of them, a visit
from q on W making a sub-visit from q on all of W nested inside it, have such keys calling
themselves (`decidability/targets/4x2-precision.md`, sections 4 and 5).

    python3 esccert.py --search FILE [PROCS] [BUDGET] > pass-and-fail.tsv
        FILE: machine and side a line; for each side the tail language's DFA (`tailcert`)
        and extcert's candidates, at K = 3, 5, with no weights, 0s or 1s, with and without
        `vw`; PASS rows as `4x2-escape-pass.tsv` holds them
    python3 esccert.py --emit PASSFILE ROOT     the modules Generated/ExtentEsc/Part<p>.lean
    python3 esccert.py --proved PASSFILE        the theorems, one machine a line, for proved=
"""
import os
import signal
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import extcert as E
import tailcert as TC
from walkabs import mirror

E.STEPS = 20000


class EM(E.Machine):
    """extcert's machine, with call edges into keys without outcomes exempt from V'"""

    def isempty(self, k):
        if k not in self.S:
            self.key(k)
            self.fixpoint()
        return not self.S[k]

    def analyze(self):
        # keys that V' looks up are added to the table; the analysis runs again until the
        # table stops growing, so that the fuel, the cost and the check that visits on tails
        # leave tails count them
        while True:
            n0 = len(self.S)
            r = super().analyze()
            if len(self.S) == n0:
                return r

    def potential(self):
        # extcert.Machine.potential, with the exemption
        K, cap = self.K, self.cap
        B = len(self.fullkeys) + 1
        edges = {}
        vw = self.vw
        vkeys = [k for k in self.fullkeys if not self.issim(k[1])]
        self.empty = set()
        for k in vkeys:
            q, f = k
            out = {}
            mf = self.mu(f[0], f[1])
            todo = [(q, x, a0, 0, 0 if f[0] else -self.wt[a0[1]][x]) for x, a0 in self.heads(f)]
            done = set()
            while todo:
                st = todo.pop()
                if st in done: continue
                done.add(st)
                q1, x1, a1, g1, D1 = st
                t = self.T[(q1, x1)]
                if t is None or t[1] == 'R': continue
                w, _, q2 = t
                delta = None if D1 is None else self.mu(a1[0], a1[1]) - mf + D1
                for f2 in self.refine(a1):
                    if self.issim(f2): continue
                    if self.isempty((q2, f2)):
                        self.empty.add((q2, f2))
                        continue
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
                for o in list(self.S[(q2, a1)]):
                    if o is None: continue
                    todo.append((o[0], w, o[1], self.gadd(g1, o[2]),
                                 E.dadd(D1, self.D[((q2, a1), o)]) if vw else 0))
            edges[k] = out
        for k in vkeys:
            for k2 in list(edges[k]):
                if k2 not in edges: edges[k2] = {}
        pot = {k: 0 for k in edges}
        index, low, onst, st, comps, cnt = {}, {}, set(), [], [], [0]
        sys.setrecursionlimit(100000)

        def strong(v):
            index[v] = low[v] = cnt[0]
            cnt[0] += 1
            st.append(v)
            onst.add(v)
            for w2 in edges[v]:
                if w2 not in index:
                    strong(w2)
                    low[v] = min(low[v], low[w2])
                elif w2 in onst:
                    low[v] = min(low[v], index[w2])
            if low[v] == index[v]:
                comp = []
                while True:
                    x = st.pop()
                    onst.discard(x)
                    comp.append(x)
                    if x == v: break
                comps.append(comp)

        for v in list(edges):
            if v not in index: strong(v)
        rank = {}
        for comp in comps:
            cs = set(comp)
            r = 0
            for v in comp:
                for w2, wt in edges[v].items():
                    if wt is None and (w2 in cs or not self.strata):
                        raise E.Fail("V' fails: a sub-visit after unbounded growth on a + word")
                    if w2 not in cs:
                        r = max(r, rank[w2] + (1 if wt is None else 0))
            for v in comp: rank[v] = r
            for v in comp:
                pot[v] = max([pot[w2] + wt for w2, wt in edges[v].items()
                              if w2 not in cs and rank[w2] == r] + [0])
            ch = False
            for it in range(len(comp) + 1):
                ch = False
                for v in comp:
                    for w2, wt in edges[v].items():
                        if w2 in cs and pot[w2] + wt > pot[v]:
                            pot[v] = pot[w2] + wt
                            ch = True
                if not ch: break
            if ch:
                raise E.Fail("V' fails: a call cycle without net descent")
        self.B, self.pot, self.rank = B, pot, rank


def run(spec, side, K, dfa, R, wt, vw, sim):
    M = EM(mirror(spec) if side == 'R' else spec, K, dfa=dfa, R=R, strata=True, wt=wt, vw=vw,
           sim=sim)
    try:
        return M.analyze(), M
    except E.Fail as e:
        return str(e), M


# ---------------------------------------------------------------- search

LIMIT = 15
WEIGHTS = ((None, False), ('zeros', False), ('ones', False), ('zeros', True), ('ones', True))


def _alarm(*a): raise TimeoutError


def classes(spec, side):
    got = TC.tail_dfa(spec, side)
    if got is not None: yield 'tail', got[0], got[1]
    for dfa, R, Ks in E.candidates(mirror(spec) if side == 'R' else spec): yield 'cand', dfa, R


def search(row, budget=40):
    spec, side = row[:2]
    if len(row) > 2: budget = row[2]
    signal.signal(signal.SIGALRM, _alarm)
    t0 = time.time()
    seen = []
    try:
        for src, dfa, R in classes(spec, side):
            for K in (3, 5):
                for wt, vw in WEIGHTS:
                    if time.time() - t0 > budget: raise StopIteration
                    sim = K if src == 'tail' else 0
                    signal.alarm(LIMIT)
                    try:
                        r, M = run(spec, side, K, dfa, R, wt, vw, sim)
                    except TimeoutError: r, M = 'timeout', None
                    except (RecursionError, AssertionError) as e: r, M = type(e).__name__, None
                    finally: signal.alarm(0)
                    if r == 'pass':
                        return '\t'.join(['PASS', spec, side, str(K), repr(dfa).replace(' ', ''),
                                          repr(sorted(R)).replace(' ', '') if R is not None else 'all',
                                          str(wt or '-'), 'vw' if vw else '-', str(sim), src,
                                          str(len(M.empty)), str(M.cost), '%.1f' % (time.time() - t0)])
                    seen.append('%s/%d/%s%s: %s' % (src, K, wt or '-', '/vw' if vw else '', r[:40]))
    except (StopIteration, TimeoutError):
        seen.append('budget')
    return 'FAIL\t%s\t%s\t%s' % (spec, side, ' | '.join(seen[-5:]))


# ---------------------------------------------------------------- Lean

def pass_rows(path):
    return [E.parse_row(line.rstrip('\n').split('\t')[:8]) for line in open(path)
            if line.strip() and not line.startswith('#') and not line.startswith('machine')]


def lean_empty(M, name):
    m, nc = M.m, max(2, M.d)
    w = lambda p: '[' + ', '.join(map(str, p)) + ']'
    items = sorted((E.acode(q, a, m, nc), f'({q}, ({w(a[0])}, {a[1]}))') for q, a in M.empty)
    t = E.lean_bt(items, 2)
    return '\n'.join([f'def {name} : Walk.BT (Fin {m} × Extent.AW 2) :=', '  ' + t[0]] + t[1:])


def lean_entry(row, name):
    from walkcert import lean_tm
    spec, side, K, dfa, R, wt, vw, sim = row
    r, M = run(spec, side, K, dfa, R, wt, vw, sim)
    assert r == 'pass', (spec, side, K, r)
    return '\n\n'.join([
        lean_tm(spec, name), E.lean_cert(M, side, name + '_cert'), lean_empty(M, name + '_empty'),
        f'theorem {name}_check : ExtentEsc.check {name} {name}_cert {name}_empty = true := by decide +kernel',
        f'theorem {name}_decided :\n    MachineDecidedBy {name} (ExtentEsc.decide {name} {name}_cert {name}_empty {name}_check) :=\n'
        f'  ExtentEsc.decided {name}_check']) + '\n'


def emit(path, root, budget=400000):
    rows = pass_rows(path)
    ents = [lean_entry(r, f'e{i + 1}') for i, r in enumerate(rows)]
    d = os.path.join(root, 'Generated', 'ExtentEsc')
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(d): os.remove(os.path.join(d, f))
    parts = []
    for j, g in enumerate(TC.groups([len(e) for e in ents], budget)):
        part = f'Part{j}'
        parts.append(part)
        doc = (f'Emitted by `decidability/docket4x2/esccert.py --emit` from rows {g[0] + 1} to '
               f'{g[-1] + 1} of `decidability/data/{os.path.basename(path)}`:\n'
               'the extent family with keys whose visits never come back decides each machine, '
               'its certificate checked in the kernel.')
        body = '\n'.join(['import Utmost.ExtentEsc', '', '/-!', doc, '-/', '',
                          'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
                          f'namespace Generated.ExtentEsc.{part}', '', 'open Utmost', '']
                         + [ents[i] for i in g] + [f'end Generated.ExtentEsc.{part}']) + '\n'
        open(os.path.join(d, part + '.lean'), 'w').write(body)
    open(os.path.join(root, 'Generated', 'ExtentEsc.lean'), 'w').write(
        ''.join(f'import Generated.ExtentEsc.{p}\n' for p in parts) +
        f'\n/-! The {len(rows)} sides of `decidability/data/{os.path.basename(path)}`, decided '
        'by the extent family with keys whose visits never come back. -/\n')
    print(f'{len(rows)} sides in {len(parts)} parts', file=sys.stderr)


def proved(path, budget=400000):
    rows = pass_rows(path)
    ents = [lean_entry(r, f'e{i + 1}') for i, r in enumerate(rows)]
    name = os.path.basename(path)
    print(f'# The machines of `{name}` as theorems for `enum emit … proved=`: the modules\n'
          f'# are those `esccert.py --emit decidability/data/{name} lean` writes, the theorems\n'
          '# `Generated.ExtentEsc.Part<p>.e<i>_decided`.')
    seen = set()
    for j, g in enumerate(TC.groups([len(e) for e in ents], budget)):
        mod = f'Generated.ExtentEsc.Part{j}'
        for i in g:
            spec = rows[i][0]
            if spec in seen: continue
            seen.add(spec)
            r = f'{mod}.e{i + 1}'
            print('\t'.join([spec, f'Utmost.ExtentEsc.decide {r} {r}_cert {r}_empty {r}_check',
                             f'{r}_decided', mod]))


if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--search':
        from multiprocessing import Pool
        rows = [tuple(l.split()[:2]) for l in open(args[1])
                if l.strip() and '_' in l.split()[0] and not l.startswith('#')]
        bud = int(args[3]) if len(args) > 3 else 40
        with Pool(int(args[2]) if len(args) > 2 else 4) as pool:
            for line in pool.imap_unordered(search, [r + (bud,) for r in rows], chunksize=1):
                print(line, flush=True)
    elif args and args[0] == '--emit':
        emit(args[1], args[2])
    elif args and args[0] == '--proved':
        proved(args[1])
    else:
        print(__doc__, file=sys.stderr)
