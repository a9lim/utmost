#!/usr/bin/env python3
"""Weights by linear programming for the extent family's ranked walk (lean/Utmost/Extent.lean).

Notes: ../targets/4x2-bounds.md. On the sides of ../data/4x2-afail-holes.tsv the extent family
with run classes (runcert.py) proves the visits end, and its ranked walk fails because no fixed
weight (`win`, `per`, the 1s, the 0s) makes every cycle of the walk outside the glider lose
weight: on the two sides looked at closely the bounds the table infers are real (a visit can
rewrite an unbounded stretch of the word into one with more period breaks, or erase it to a
run of 0s), not an artifact of the inference.

What this script uses: with the classes fixed, nothing but the bounds depends on the weights.
The table's outcomes are a least fixpoint of the cell process that never reads a bound, and
so are V' (without `wv`), the glider and the walk graph. The bounds are the least solution of

    D(e) >= hw + cut + sum of D(sub-visit outcomes)      one inequality per derivation of e
    D(e) >= mu(the word past its full key)               an outcome of the blank word

and the ranked walk asks, inside each strongly connected part of the walk outside the glider,
for potentials with phi(u) >= phi(v) + d + 1 on every cell-process path u -> v, d its bound.
`hw` (the head cell of an empty prefix moving into it), `cut` (the cells a step right pushes
past the new prefix) and `mu` are sums of entries wt[l][x], so the whole of A is linear in the
weights. A MILP (scipy's HiGHS: weights integers in 0..WMAX, wt[0][0] = 0, bounds and
potentials continuous) finds weights or proves there are none for these classes; extcert then
checks the weights exactly as it checks any (Machine(..., wt=W)), with the clip raised, since
the kernel has none. The certificates are plain Extent certificates: `Extent.decided` needs no
new Lean.

The candidate classes (search), cheapest first: run classes (runcert.run_class) of the walk
family's cycle blocks and of 0, 1, 01, 001, 011, each rotation, K2 2 and 3, K 3 to 5; run classes
of the periods of the words real walks are still running on (real_blocks: a glider whose word
is a periodic run needs its period); runs of one symbol counted mod 2 to 6 (a glider that drags
a 1 at a depth fixed mod 3 needs the count); phase-free runs of the longer blocks counted mod 1
to 3; on sides whose tails are finite and not the blank word alone, run classes times the exact
tails (tail_words, exact_dfa), R the tail classes and their visits simulated (`sim`), so that
V' asks no more than the walk family's V did; then extcert's learnt and k-testable classes at
K = 3. Rows of the pass list are extcert.py's (machine, side, K, DFA rows, R, weights, -, sim)
and then the candidate, the tries and the seconds.

python3 lpcert.py SPEC SIDE                       the search on one side
python3 lpcert.py --search FILE [PROCS] > out     every side of FILE (machine, side per line)
python3 lpcert.py --emit FILE LEANROOT [BUDGET]   Lean modules Generated/ExtentLP/Part<i>.lean,
                                                  for `lake build ExtentLPBatch`
python3 lpcert.py --proved FILE [BUDGET]          the proved list for `enum emit ... proved=`
"""
import sys, os, time, signal
import numpy as np
import extcert
import runcert
from extcert import Machine, Fail
from walkabs import mirror, table, left_forever

WMAX = 8
CLIP = 400   # the bounds Python carries; the kernel has no clip


class _Capture(Exception):
    pass


class _Probe(Machine):
    """extcert's analysis up to the ranked walk, which it hands back instead of checking"""
    def ranked_walk(self, succw, G):
        self.succw, self.G = succw, G
        raise _Capture


def _lin_mu(M, v, l):
    out = []
    for x in reversed(v):
        out.append((l, x)); l = M.dfa[l][x]
    return out


def _lin_cut(M, w, a):
    q = (w,) + a[0]
    return _lin_mu(M, q[len(M.cons(w, a)[0]):], a[1])


def _paths(M, q, x, a, G):
    """the paths of the cell process (extcert's procd): (outcome, sub-visit entries, cut)"""
    t = M.T[(q, x)]
    if t is None: return [(None, [], [])]
    w, dr, q2 = t
    if dr == 'R':
        return [((q2, M.cons(w, a), G), [], _lin_cut(M, w, a))]
    k2 = (q2, a); out = []
    for o in M.S.get(k2, ()):
        if o is None: out.append((None, [], [])); continue
        for oo, subs, c in _paths(M, o[0], w, o[1], M.gadd(G, o[2])):
            out.append((oo, [(k2, o)] + subs, c))
    return out


def prepare(spec, side, dfa, K, R=None, sim=0):
    """the machine with its table, walk graph and glider; or the verdict that stops it first"""
    M = _Probe(mirror(spec) if side == 'R' else spec, K, dfa=dfa, R=R, strata=True,
               wt=tuple((0, 0) for _ in dfa), sim=sim)
    try:
        M.analyze()
    except _Capture:
        return M, None
    except Fail as e:
        return M, str(e)
    return M, 'no ranked walk'


def system(M):
    """the derivations of the table's outcomes and the walk's paths inside a strongly
    connected part outside the glider"""
    der = {}
    for k, outs in M.S.items():
        q, A = k
        if M.isblank(A):
            b = M.base[q]
            if isinstance(b, tuple):
                r, word = b; f = M.full(word)
                o = (r, f, min(M.cap, extcert.ext(word)))
                der[(k, o)] = [(_lin_mu(M, word[len(f[0]):], 0), [], None)]
            continue
        for x, a0 in M.heads(A):
            hw = [] if A[0] else [(a0[1], x)]
            for oo, subs, c in _paths(M, q, x, a0, 0):
                if oo is None: continue
                o = (oo[0], oo[1], M.wgrow(A, x, a0, oo))
                der.setdefault((k, o), []).append((c, subs, hw))
    succw, G = M.succw, M.G
    nodes = [u for u in succw if u not in G]
    sf = lambda u: [v for v in succw[u] if v is not None and v not in G]
    comp = {}
    for i, c in enumerate(runcert.sccs(nodes, sf)):
        for u in c: comp[u] = i
    walk = []
    for u in nodes:
        for oo, subs, c in _paths(M, u[0], 0, u[1], 0):
            if oo is None: continue
            v = (oo[0], oo[1])
            if v in G or comp.get(v) != comp[u]: continue
            walk.append((u, v, subs, c))
    return der, walk


def solve(M, der, walk, wmax=WMAX, time_limit=30):
    """integer weights for which the system has a solution, or None"""
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import coo_matrix
    need = set(); todo = [s for _, _, subs, _ in walk for s in subs]
    while todo:
        e = todo.pop()
        if e in need: continue
        need.add(e)
        for c, subs, hw in der[e]: todo += subs
    wv = [(l, x) for l in range(M.d) for x in range(M.n) if (l, x) != (0, 0)]
    wi = {v: i for i, v in enumerate(wv)}
    ents = sorted(need, key=repr)
    ei = {e: len(wv) + i for i, e in enumerate(ents)}
    wn = sorted({u for u, _, _, _ in walk} | {v for _, v, _, _ in walk}, key=repr)
    pi = {u: len(wv) + len(ents) + i for i, u in enumerate(wn)}
    nv = len(wv) + len(ents) + len(wn)
    R, C, V, lb = [], [], [], []
    def row(cf, b):
        i = len(lb)
        for j, v in cf.items():
            if v: R.append(i); C.append(j); V.append(v)
        lb.append(b)
    def addw(cf, lst, s):
        for lx in lst:
            if lx != (0, 0): cf[wi[lx]] = cf.get(wi[lx], 0) + s
    for e in ents:
        for c, subs, hw in der[e]:
            cf = {ei[e]: 1.0}
            addw(cf, c, -1)
            if hw is not None:
                addw(cf, hw, +1)
                for s in subs: cf[ei[s]] = cf.get(ei[s], 0) - 1
            row(cf, 0.0)
    for u, v, subs, c in walk:
        cf = {pi[u]: 1.0}
        cf[pi[v]] = cf.get(pi[v], 0) - 1
        addw(cf, c, -1)
        for s in subs: cf[ei[s]] = cf.get(ei[s], 0) - 1
        row(cf, 1.0)
    A = coo_matrix((V, (R, C)), shape=(len(lb), nv)).tocsr()
    lo = np.full(nv, -np.inf); hi = np.full(nv, np.inf)
    lo[:len(wv)] = 0; hi[:len(wv)] = wmax
    integ = np.zeros(nv); integ[:len(wv)] = 1
    cost = np.zeros(nv); cost[:len(wv)] = 1
    res = milp(cost, constraints=LinearConstraint(A, np.array(lb), np.inf), bounds=Bounds(lo, hi),
               integrality=integ, options={'time_limit': time_limit})
    if res.x is None: return None
    W = [[0] * M.n for _ in range(M.d)]
    for (l, x), i in wi.items(): W[l][x] = int(round(res.x[i]))
    return tuple(tuple(r) for r in W)


def check(spec, side, dfa, K, W, R=None, sim=0):
    """extcert's whole check with weights W"""
    old = extcert.CLIP; extcert.CLIP = CLIP
    try:
        M = Machine(mirror(spec) if side == 'R' else spec, K, dfa=dfa, R=R, strata=True, wt=W, sim=sim)
        try: r = M.analyze()
        except Fail as e: r = str(e)
    finally:
        extcert.CLIP = old
    return r, M


def attempt(spec, side, dfa, K, R=None, time_limit=30, sim=0, limit=None):
    """(verdict, weights); with `limit`, the Python parts are cut at that many seconds each
    (an alarm, which is kept away from the solver: HiGHS has its own time limit, and an alarm
    raised inside its threads can leave them hanging)"""
    cut = (lambda f: _timed(f, limit)) if limit else (lambda f: f())
    res = cut(lambda: prepare(spec, side, dfa, K, R, sim))
    if res == 'timeout': return 'timeout', None
    M, v = res
    if v is not None: return v, None
    res = cut(lambda: system(M))
    if res == 'timeout': return 'timeout', None
    der, walk = res
    W = solve(M, der, walk, time_limit=time_limit)
    if W is None: return 'no weights', None
    res = cut(lambda: check(spec, side, dfa, K, W, R, sim))
    if res == 'timeout': return 'timeout', None
    return res[0], W

# ---------------------------------------------------------------- the search

def _alarm(*a): raise TimeoutError


def _canon(b):
    return min(runcert.rotations(b))


def _wstep(T, q, L, fuel=20000):
    """a step of the real walk: head on a blank right of L (nearest cell first)"""
    tape = {}
    for i, x in enumerate(L): tape[-(i + 1)] = x
    pos = 0; lo = -len(L)
    for _ in range(fuel):
        if pos < lo:
            lo = pos
            if left_forever(T, q): return 'E'
        a = T[(q, tape.get(pos, 0))]
        if a is None: return 'H'
        tape[pos] = a[0]; pos += 1 if a[1] == 'R' else -1; q = a[2]
        if pos == 1:
            out = [tape.get(i, 0) for i in range(0, min(min(tape), -len(L)) - 1, -1)]
            while out and out[-1] == 0: out.pop()
            return (q, tuple(out))
    return '?'


def real_blocks(spec, side, Pmax=6, n=600, steps=120, seed=3):
    """the blocks (least rotation, primitive) of the stretches at least 2P + 2 cells long with
    a period P <= Pmax in the words that real walks are still running on after `steps` steps,
    from random and from planted periodic words; most cells first. A glider whose word is a
    periodic run (as `(10110)^k 11` on `---0LB_1LC0RD_1LA0RD_1RD1RC` L) gives its period."""
    import random
    T, m = table(mirror(spec) if side == 'R' else spec)
    rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
    rnd = random.Random(seed)
    cnt = {}
    for t in range(n):
        if t % 2:
            L = tuple(rnd.randint(0, 1) for _ in range(rnd.randint(0, 24)))
        else:
            b = tuple(rnd.randint(0, 1) for _ in range(rnd.randint(1, 6)))
            L = (tuple(rnd.randint(0, 1) for _ in range(rnd.randint(0, 4))) + b * rnd.randint(2, 6)
                 + tuple(rnd.randint(0, 1) for _ in range(rnd.randint(0, 5))))
        q = rnd.choice(rent); r = None
        for i in range(steps):
            r = _wstep(T, q, L)
            if not isinstance(r, tuple) or len(r[1]) > 400: break
            q, L = r
        if not isinstance(r, tuple): continue
        for P in range(1, Pmax + 1):
            i = 0
            while i + P < len(L):
                j = i
                while j + P < len(L) and L[j] == L[j + P]: j += 1
                if j - i + P >= 2 * P + 2:
                    key = _canon(L[i:i + P])
                    if any(key) and runcert.minper(key * 3) == P:
                        cnt[key] = cnt.get(key, 0) + (j - i + P) // P
                i = max(j, i + 1)
    return sorted(cnt, key=lambda b: (-cnt[b], len(b), b))


def _norm(w):
    w = list(w)
    while w and w[-1] == 0: w.pop()
    return tuple(w)


def tail_words(spec, side, N=200, maxlen=24):
    """the words visits reach from the blank word (extcert.run_visit), closed under taking the
    tail: a finite set, or None past N words or maxlen cells"""
    T, m = table(mirror(spec) if side == 'R' else spec)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    W = {()}; todo = [()]
    while todo:
        u = todo.pop()
        new = [_norm(u[1:])] if u else []
        for q in lent:
            r, v = extcert.run_visit(T, u, q)
            if v is not None: new.append(v)
        for v in new:
            if v not in W:
                if len(W) >= N or len(v) > maxlen: return None
                W.add(v); todo.append(v)
    return W


def exact_dfa(W):
    """a reverse DFA with one class for each word of W (closed under tails) and one for the
    rest (the sink)"""
    words = sorted(W, key=lambda w: (len(w), w))
    idx = {w: i for i, w in enumerate(words)}; sink = len(words)
    rows = [tuple(idx.get(_norm((x,) + w), sink) for x in (0, 1)) for w in words]
    rows.append((sink, sink))
    return tuple(rows), sink


def dfa_product(A, B):
    """the product of two reverse DFAs, reachable part, class 0 the pair of blanks; and the
    pair each class stands for"""
    idx = {(0, 0): 0}; order = [(0, 0)]; rows = []; i = 0
    while i < len(order):
        a, b = order[i]; i += 1
        row = []
        for x in (0, 1):
            st = (A[a][x], B[b][x])
            if st not in idx: idx[st] = len(order); order.append(st)
            row.append(idx[st])
        rows.append(tuple(row))
    return tuple(rows), order


def candidates(spec, side):
    """(tag, DFA, R, Ks, sim), cheapest first, each DFA once"""
    seen = set()
    try:
        bl = runcert.cycle_blocks(spec, side)
    except Exception:
        bl = []
    blocks = []
    for b in list(bl) + [(0,), (1,), (0, 1), (0, 0, 1), (0, 1, 1)]:
        if _canon(b) not in blocks: blocks.append(_canon(b))
    def fresh(dfa):
        if dfa in seen: return False
        seen.add(dfa); return True
    for b in blocks:
        for r in sorted(runcert.rotations(b)):
            for K2 in (2, 3):
                for kind in ('win', 'per'):
                    dfa, _ = runcert.run_class(r, K2, 1, kind)
                    if fresh(dfa): yield ('run', ''.join(map(str, r)), K2, 1, kind), dfa, None, (3, 4, 5), 0
    try:
        rb = [b for b in real_blocks(spec, side) if b not in blocks][:6]
    except Exception:
        rb = []
    for b in rb:
        for r in sorted(runcert.rotations(b)):
            for K2 in (2, 3):
                dfa, _ = runcert.run_class(r, K2, 1, 'win')
                if fresh(dfa): yield ('run', ''.join(map(str, r)), K2, 1, 'win'), dfa, None, (3, 5), 0
    blocks += rb
    for x in (0, 1):
        for mod in (2, 3, 4, 5, 6):
            for K2 in (1, 2, 3):
                dfa, _ = runcert.run_class((x,), K2, mod, 'win')
                if fresh(dfa): yield ('run', str(x), K2, mod, 'win'), dfa, None, (3, 4), 0
    for b in blocks:
        if len(b) < 2: continue
        for mod in (1, 2, 3):
            dfa, _ = runcert.run_class(b, 2, mod, 'win-free')
            if fresh(dfa): yield ('run', ''.join(map(str, b)), 2, mod, 'win-free'), dfa, None, (3, 4), 0
    # the tails exact: with every class a tail, V' has to end the visits on every word; with
    # the finite tail set as classes of their own (R) and simulated (sim), only on those
    W = tail_words(spec, side)
    if W is not None and len(W) > 1:
        E, sink = exact_dfa(W)
        sim = max(len(w) for w in W)
        for b in blocks:
            for r in sorted(runcert.rotations(b)):
                d1, _ = runcert.run_class(r, 2, 1, 'win')
                dfa, order = dfa_product(d1, E)
                R = frozenset(i for i, (x, y) in enumerate(order) if y != sink)
                if fresh(dfa): yield ('tails', ''.join(map(str, r)), 2, 1, 'win'), dfa, R, (3, 4), sim
    sp = mirror(spec) if side == 'R' else spec
    for dfa, R, Ks in extcert.candidates(sp):
        if fresh(dfa): yield ('learnt',), dfa, R, (3,), 0


def _timed(fn, limit):
    """fn() cut at `limit` seconds: its value, or 'timeout'"""
    signal.signal(signal.SIGALRM, _alarm)
    try:
        signal.alarm(limit)
        try:
            return fn()
        finally:
            signal.alarm(0)
    except TimeoutError:
        return 'timeout'


def search(row, limit=12, cap=45, only=None):
    """the first candidate whose weights pass: a line of the pass list, or of the misses.
    `only`: a predicate on the candidate tags, to try a subset"""
    spec, side = row
    t = time.time(); seen = {}; n = 0
    gen = candidates(spec, side)
    while time.time() - t < cap:
        item = _timed(lambda: next(gen, None), 60)
        if item == 'timeout': seen['candidate timeout'] = 1; break
        if item is None: break
        tag, dfa, R, Ks, sim = item
        if only is not None and not only(tag): continue
        for K in Ks:
            n += 1
            r, W = attempt(spec, side, dfa, K, R, time_limit=limit, sim=sim, limit=limit)
            if r == 'pass':
                return '\t'.join([spec, side, str(K), repr(dfa).replace(' ', ''),
                                  'all' if R is None else repr(sorted(R)).replace(' ', ''),
                                  repr(W).replace(' ', ''), '-', str(sim) if sim else '-',
                                  repr(tag).replace(' ', ''),
                                  str(n), '%.1f' % (time.time() - t)])
            key = r.split(' (')[0]
            seen[key] = seen.get(key, 0) + 1
            if time.time() - t > cap: break
    return '\t'.join([spec, side, 'miss', repr(seen), str(n), '%.1f' % (time.time() - t)])


def _search_safe(row):
    try:
        return search(row)
    except Exception as e:
        return '\t'.join([row[0], row[1], 'miss', repr({'crash': type(e).__name__}), '0', '0'])

# ---------------------------------------------------------------- Lean

def pass_rows(path):
    rows = []
    for line in open(path):
        if line.startswith('#') or line.startswith('machine'): continue
        f = line.rstrip('\n').split('\t')
        if len(f) < 3 or f[2] == 'miss': continue
        rows.append(extcert.parse_row(f[:8]))
    return rows


def groups(sizes, budget):
    out, cur, size = [], [], 0
    for i, s in enumerate(sizes):
        if cur and size + s > budget:
            out.append(cur); cur, size = [], 0
        cur.append(i); size += s
    if cur: out.append(cur)
    return out


def entries(path):
    old = extcert.CLIP; extcert.CLIP = CLIP
    try:
        return [extcert.lean_entry(spec, side, K, f'w{i + 1}', dfa, R, wt, vw, sim)
                for i, (spec, side, K, dfa, R, wt, vw, sim) in enumerate(pass_rows(path))]
    finally:
        extcert.CLIP = old


def emit(path, root, budget=400000):
    rows = pass_rows(path)
    ents = entries(path)
    d = os.path.join(root, 'Generated', 'ExtentLP')
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(d): os.remove(os.path.join(d, f))
    parts = []
    for j, g in enumerate(groups([len(e) for e in ents], budget)):
        part = f'Part{j}'
        parts.append(part)
        doc = (f'Emitted by `decidability/docket4x2/lpcert.py --emit` from rows {g[0] + 1} to '
               f'{g[-1] + 1} of `decidability/data/{os.path.basename(path)}`:\n'
               'the extent family with weights found by linear programming decides each machine, '
               'its certificate checked in the kernel.')
        body = '\n'.join(['import Utmost.Extent', '', '/-!', doc, '-/', '',
                          'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
                          f'namespace Generated.ExtentLP.{part}', '', 'open Utmost', '']
                         + [ents[i] for i in g] + [f'end Generated.ExtentLP.{part}']) + '\n'
        open(os.path.join(d, part + '.lean'), 'w').write(body)
    open(os.path.join(root, 'Generated', 'ExtentLP.lean'), 'w').write(
        ''.join(f'import Generated.ExtentLP.{p}\n' for p in parts) +
        f'\n/-! The {len(rows)} machines of `decidability/data/{os.path.basename(path)}`, decided '
        'by the extent family with weights found by linear programming. -/\n')
    print(f'{len(rows)} machines in {len(parts)} parts', file=sys.stderr)


def proved(path, budget=400000):
    """the theorems of the emitted modules, one machine a line, for the class run's proved="""
    rows = pass_rows(path)
    ents = entries(path)
    name = os.path.basename(path)
    print(f'# The machines of `{name}` as theorems for `enum emit … proved=`: the modules\n'
          f'# are those `lpcert.py --emit decidability/data/{name} lean` writes, the theorems\n'
          '# `Generated.ExtentLP.Part<p>.w<i>_decided`.')
    for j, g in enumerate(groups([len(e) for e in ents], budget)):
        mod = f'Generated.ExtentLP.Part{j}'
        for i in g:
            r = f'{mod}.w{i + 1}'
            print('\t'.join([rows[i][0], f'Utmost.Extent.decide {r} {r}_cert {r}_check',
                             f'{r}_decided', mod]))


if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--search':
        from multiprocessing import Pool
        rows = [tuple(l.split()[:2]) for l in open(args[1])
                if '_' in l.split()[0] and not l.startswith('#')]
        with Pool(int(args[2]) if len(args) > 2 else 4) as pool:
            for line in pool.imap_unordered(_search_safe, rows, chunksize=1):
                print(line, flush=True)
    elif args and args[0] == '--emit':
        emit(args[1], args[2], int(args[3]) if len(args) > 3 else 400000)
    elif args and args[0] == '--proved':
        proved(args[1], int(args[2]) if len(args) > 2 else 400000)
    else:
        print(search((args[0], args[1])))
