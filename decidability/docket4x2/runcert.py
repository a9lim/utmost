#!/usr/bin/env python3
"""Run classes for the extent family (lean/Utmost/Extent.lean): certificates where A fails.

Notes: ../targets/4x2-refine.md. On the sides of ../data/4x2-afail-holes.tsv the walk family's
tails are finite and only its walk check A fails: the abstract walk over K-prefix words has a
cycle outside the glider. The cycles mostly rest on one shape: a periodic run on top of the
left word that grows by eating the word below it a bounded chunk a round. The K-prefix cannot
see where the run ends, and what falls along the walk is the part below the run.

The extent family already has a carrier for that: abstract words (p, l), l the class of the
rest under any reverse DFA, and a ranked walk whose measure sums wt[class below][cell] over the
rest. This script supplies the two pieces it lacks:

  run classes   a top-down classifier of the rest: strip the copies of a block b from its top
                (their number mod `mod`), then record the next K2 cells (periodic_window); the
                product with topwin(k) adds the top k cells of the word. Any top-down classifier
                turns into a reverse DFA by the function construction (reverse_dfa): the class
                of u is the map s -> the class u ends in from s, plus a nonblank flag, Moore-
                minimized, class 0 the blank word alone. The table's least fixpoint then does
                the work of shift rules: a visit down the run is the recursion through the keys
                (q, ([], l)) with l a run class.
  window weights  a cell weighs 1 if, with the |b| - 1 cells below it, it is not a window of
                b's period ('win'), or if it differs from the cell |b| below it ('per'). The
                run weighs nothing inside, the word below about one per cell that breaks the
                period, so eating it lowers the measure, where the 1s, the 0s and the extent
                rise or stay level.
  phase-free    kinds 'win-free' and 'per-free' strip copies of any rotation of b, counted
                mod `mod` (free_chain): the rotation the run starts in is part of the class
                rather than fixed in advance.

The search per side (search): the blocks of the walk family's failing cycle (the periods of its
nodes' prefixes, cycle_blocks), each rotation, K2 in 2, 3, both weights, K in 3, 4, 5, every
class a tail, strata on, then the phase-free kinds with counts mod 1 and 2; the first that
passes extcert.py's whole check. Rows of the pass list
are extcert.py's (machine, side, K, DFA rows, R, weights, -) and then the run class (block,
K2, mod, kind), so extcert.lean_entry emits them unchanged.

python3 runcert.py SPEC SIDE                      the search on one side
python3 runcert.py --search FILE [PROCS] > out    every side of FILE (machine, side per line)
python3 runcert.py --emit FILE LEANROOT [BUDGET]  Lean modules Generated/ExtentRun/Part<i>.lean,
                                                  for `lake build ExtentRunBatch`
python3 runcert.py --test FILE [N]                the first N rows of a pass list as a scratch
                                                  module on stdout
"""
import sys, os, itertools, time, signal
from walkabs import table, mirror
from walkref import tc_tail_set, lfp
import extcert
from extcert import Machine, Fail

# ---------------------------------------------------------------- classes

def reverse_dfa(states, start, fwd, out, n=2):
    """A top-down classifier (fwd(s, x) its step from state s reading the next cell from the
    top, out(s) its class, after the word followed by blanks for ever) as a reverse DFA in
    extcert.py's format: rows dfa[l][x] = the class of x :: u for u of class l, class 0 the
    blank word alone. Returns the rows and, per class, (the classifier's class from `start`,
    nonblank)."""
    states = list(states); idx = {s: i for i, s in enumerate(states)}
    N = len(states)
    def out_end(s):
        for _ in range(3 * N + 3): s = fwd(s, 0)
        return out(s)
    F0 = tuple(out_end(s) for s in states)
    assert tuple(F0[idx[fwd(s, 0)]] for s in states) == F0, 'not invariant under trailing blanks'
    init = (F0, False)
    cls = {init: 0}; order = [init]; trans = []
    i = 0
    while i < len(order):
        F, nb = order[i]; i += 1
        row = []
        for x in range(n):
            st = (tuple(F[idx[fwd(s, x)]] for s in states), nb or x != 0)
            if st not in cls:
                cls[st] = len(order); order.append(st)
            row.append(cls[st])
        trans.append(row)
        if len(order) > 20000: raise ValueError('too many classes')
    s0 = idx[start]
    lab = [(0,) if k == 0 else (1, F[s0], nb) for k, (F, nb) in enumerate(order)]
    keys = {}
    blk = [keys.setdefault(lab[k], len(keys)) for k in range(len(order))]
    while True:
        keys = {}
        nb2 = [keys.setdefault((blk[k],) + tuple(blk[t] for t in trans[k]), len(keys))
               for k in range(len(order))]
        if len(keys) == len(set(blk)): break
        blk = nb2
    ren = {blk[0]: 0}; q = [0]
    while q:
        k = q.pop(0)
        for t in trans[k]:
            if blk[t] not in ren: ren[blk[t]] = len(ren); q.append(t)
    rep = {}
    for k in range(len(order)): rep.setdefault(ren[blk[k]], k)
    dfa = tuple(tuple(ren[blk[t]] for t in trans[rep[c]]) for c in range(len(ren)))
    label = {c: (order[rep[c]][0][s0], order[rep[c]][1]) for c in range(len(ren))}
    return dfa, label


def periodic_window(b, K2, mod=1):
    """Top-down: the rest is b^j v with v not starting with b; the class is (j mod `mod`, the
    first K2 cells of v), or 'blank' for a word that ends inside a run of blanks."""
    P = len(b)
    states = []
    for jm in range(mod):
        for t in range(P): states.append(('run', jm, b[:t]))
        for L in range(K2 + 1):
            for w in itertools.product((0, 1), repeat=L): states.append(('win', jm, w))
    def fwd(s, x):
        if s[0] == 'run':
            _, jm, buf = s
            if x == b[len(buf)]:
                if len(buf) + 1 == P: return ('run', (jm + 1) % mod, ())
                return ('run', jm, buf + (x,))
            return ('win', jm, (buf + (x,))[:K2])
        _, jm, w = s
        return ('win', jm, w + (x,)) if len(w) < K2 else s
    def out(s):
        if s[0] == 'run':
            _, jm, buf = s
            if not any(b): return ('blank',)
            return (jm, (buf + (0,) * K2)[:K2])
        _, jm, w = s
        return (jm, (w + (0,) * K2)[:K2])
    return states, ('run', 0, ()), fwd, out


def free_chain(stages, K2):
    """Top-down and phase-free: for each stage (b, mod) in turn, if the next |b| cells are a
    rotation r of b, strip the copies of r (count mod `mod`); then record the next K2 cells.
    The class is, per stage, the rotation met (or None) and its count, and the window; a word
    that ends inside a run of blanks gives the stages before it and 'blank'."""
    def enter(i, cs, cells):
        s = ('pre', i, cs, ()) if i < len(stages) else ('win', cs, ())
        for y in cells: s = fwd(s, y)
        return s
    def fwd(s, x):
        if s[0] == 'win':
            _, cs, w = s
            return s if len(w) >= K2 else ('win', cs, w + (x,))
        if s[0] == 'pre':
            _, i, cs, buf = s
            b, mod = stages[i]
            buf = buf + (x,)
            if len(buf) < len(b): return ('pre', i, cs, buf)
            if buf in rotations(b): return ('run', i, cs + ((buf, 1 % mod),), buf, ())
            return enter(i + 1, cs + ((None, 0),), buf)
        _, i, cs, r, part = s
        b, mod = stages[i]
        if x == r[len(part)]:
            if len(part) + 1 == len(r):
                rr, jm = cs[-1]
                return ('run', i, cs[:-1] + ((rr, (jm + 1) % mod),), r, ())
            return ('run', i, cs, r, part + (x,))
        return enter(i + 1, cs, part + (x,))
    def out(s):
        if s[0] == 'win':
            _, cs, w = s
            return (cs, (w + (0,) * K2)[:K2])
        if s[0] == 'pre': return ('pre', s[1], s[2], s[3])
        _, i, cs, r, part = s
        if not any(r): return (cs[:-1], 'blank')
        return ('run', i, cs, part)
    start = ('pre', 0, (), ())
    seen = {start}; todo = [start]
    while todo:
        s = todo.pop()
        for x in (0, 1):
            t = fwd(s, x)
            if t not in seen: seen.add(t); todo.append(t)
    return sorted(seen, key=str), start, fwd, out


def topwin(k):
    """Top-down: the first k cells (blanks past the end)."""
    states = [w for L in range(k + 1) for w in itertools.product((0, 1), repeat=L)]
    return states, (), (lambda w, x: w + (x,) if len(w) < k else w), (lambda w: (w + (0,) * k)[:k])


def product(*cls):
    sts = list(itertools.product(*[c[0] for c in cls]))
    return (sts, tuple(c[1] for c in cls),
            lambda s, x: tuple(c[2](si, x) for c, si in zip(cls, s)),
            lambda s: tuple(c[3](si) for c, si in zip(cls, s)))


def rotations(b):
    return {tuple(b[i:] + b[:i]) for i in range(len(b))}


def win_weights(dfa, label, b, which=1):
    """wt[l][x] = 1 unless x and the top |b| - 1 cells of a word of class l (component `which`
    of the class, a topwin) are a window of b's period"""
    P = len(b); rot = rotations(tuple(b))
    return tuple(tuple(0 if (l == 0 and x == 0) or (x,) + tuple(label[l][0][which][:P - 1]) in rot
                       else 1 for x in (0, 1)) for l in range(len(dfa)))


def period_weights(dfa, label, P, which=1):
    """wt[l][x] = 1 if x differs from the cell P below it (the top P cells of a word of class l
    are component `which` of its class, a topwin(P))"""
    return tuple(tuple(0 if (l == 0 and x == 0) or label[l][0][which][P - 1] == x else 1
                       for x in (0, 1)) for l in range(len(dfa)))


_cache = {}


def run_class(b, K2, mod, kind):
    """the reverse DFA and weights of a run class: kind 'win', 'per' or 'none' (no weights);
    with '-free' (as in 'win-free') the run is of any rotation of b (`free_chain`)"""
    key = (b, K2, mod, kind)
    if key not in _cache:
        P = len(b)
        base = kind[:-5] if kind.endswith('-free') else kind
        cls = free_chain([(b, mod)], K2) if kind.endswith('-free') else periodic_window(b, K2, mod)
        k = max(1, P - 1) if base == 'win' else P if base == 'per' else 1
        dfa, lab = reverse_dfa(*product(cls, topwin(k)))
        wt = win_weights(dfa, lab, b) if base == 'win' else period_weights(dfa, lab, P) if base == 'per' else None
        _cache[key] = (dfa, wt)
    return _cache[key]

# ---------------------------------------------------------------- the walk family's cycle

def sccs(nodes, succ):
    index = {}; low = {}; onst = set(); stk = []; comps = []; c = [0]
    sys.setrecursionlimit(100000)
    def strong(v):
        index[v] = low[v] = c[0]; c[0] += 1; stk.append(v); onst.add(v)
        for w in succ(v):
            if w not in index: strong(w); low[v] = min(low[v], low[w])
            elif w in onst: low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = []
            while True:
                x = stk.pop(); onst.discard(x); comp.append(x)
                if x == v: break
            comps.append(comp)
    for v in nodes:
        if v not in index: strong(v)
    return comps


def minper(p):
    for P in range(1, len(p)):
        if all(p[i] == p[i + P] for i in range(len(p) - P)): return P
    return len(p)


def cycle_blocks(spec, side, K=7, Pmax=4):
    """the blocks (least rotation) of the periodic parts of the prefixes on the walk family's
    cycles outside the glider (walkref.py at K, translated cyclers as escapes), most frequent
    first"""
    sp = mirror(spec) if side == 'R' else spec
    T, m = table(sp)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
    R, base = tc_tail_set(T, lent, W=8)
    if R is None: return []
    S, proc = lfp(T, lent, base, K)
    starts = [(q, ()) for q in rent]
    succ = {}; todo = list(starts); seen = set(starts)
    while todo:
        u = todo.pop()
        succ[u] = proc(u[0], 0, u[1])
        for v in succ[u]:
            if v is None or v == 'E' or v in seen: continue
            seen.add(v); todo.append(v)
    G = set(succ); ch = True
    while ch:
        ch = False
        for u in list(G):
            if any(v is None or v == 'E' or v not in G for v in succ[u]): G.discard(u); ch = True
    sf = lambda u: [v for v in succ[u] if v is not None and v != 'E' and v not in G]
    cnt = {}
    for comp in sccs([u for u in succ if u not in G], sf):
        if len(comp) == 1 and comp[0] not in sf(comp[0]): continue
        for q, p in comp:
            for start in range(len(p) - 1):
                tail = p[start:]
                P = minper(tail)
                if P <= Pmax and len(tail) >= P + 2:
                    key = min(rotations(tail[:P]))
                    cnt[key] = cnt.get(key, 0) + 1
    return sorted(cnt, key=lambda b: (-cnt[b], b))

# ---------------------------------------------------------------- the search

def _alarm(*a): raise TimeoutError


def attempt(spec, side, b, K2, mod, kind, K, limit=8):
    dfa, wt = run_class(b, K2, mod, kind)
    sp = mirror(spec) if side == 'R' else spec
    M = Machine(sp, K, dfa=dfa, R=None, strata=True, wt=wt)
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(limit)
    try:
        r = M.analyze()
    except Fail as e:
        r = str(e)
    except TimeoutError:
        r = 'timeout'
    finally:
        signal.alarm(0)
    return r, M, dfa, wt


def candidates(spec, side):
    bl = cycle_blocks(spec, side)
    for b in bl:
        for r in sorted(rotations(b)):
            for K2 in (2, 3):
                for kind in ('win', 'per'):
                    yield r, K2, 1, kind
    # then runs of any rotation, counted mod 1 or 2
    for b in bl:
        for mod in (1, 2):
            for K2 in (2, 3):
                for kind in ('win-free', 'per-free'):
                    yield b, K2, mod, kind


def search(row, Ks=(3, 4, 5)):
    """the first run class that passes on a side: a line of the pass list, or of the misses"""
    spec, side = row
    t = time.time(); seen = {}; n = 0
    for b, K2, mod, kind in candidates(spec, side):
        for K in Ks:
            n += 1
            r, M, dfa, wt = attempt(spec, side, b, K2, mod, kind, K)
            if r == 'pass':
                return '\t'.join([spec, side, str(K), repr(dfa).replace(' ', ''), 'all',
                                  repr(wt).replace(' ', ''), '-', ''.join(map(str, b)), str(K2),
                                  str(mod), kind, str(M.cost), '%.1f' % (time.time() - t)])
            seen[r] = seen.get(r, 0) + 1
    return '\t'.join([spec, side, 'miss', repr(seen), str(n), '%.1f' % (time.time() - t)])

# ---------------------------------------------------------------- Lean

def pass_rows(path):
    rows = []
    for line in open(path):
        if line.startswith('#') or line.startswith('machine'): continue
        f = line.rstrip('\n').split('\t')
        if len(f) < 3 or f[2] == 'miss': continue
        rows.append(extcert.parse_row(f[:7]))
    return rows


def emit(path, root, budget=400000):
    rows = pass_rows(path)
    d = os.path.join(root, 'Generated', 'ExtentRun')
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(d): os.remove(os.path.join(d, f))
    entries = [extcert.lean_entry(spec, side, K, f'r{i + 1}', dfa, R, wt, vw, sim)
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
        doc = (f'Emitted by `decidability/docket4x2/runcert.py --emit` from rows {g[0] + 1} to '
               f'{g[-1] + 1} of `decidability/data/{os.path.basename(path)}`:\n'
               'the extent family with run classes decides each machine, its certificate checked '
               'in the kernel.')
        body = '\n'.join(['import Utmost.Extent', '', '/-!', doc, '-/', '',
                          'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
                          f'namespace Generated.ExtentRun.{part}', '', 'open Utmost', '']
                         + [entries[i] for i in g] + [f'end Generated.ExtentRun.{part}']) + '\n'
        open(os.path.join(d, part + '.lean'), 'w').write(body)
    open(os.path.join(root, 'Generated', 'ExtentRun.lean'), 'w').write(
        ''.join(f'import Generated.ExtentRun.{p}\n' for p in parts) +
        f'\n/-! The {len(rows)} machines of `decidability/data/{os.path.basename(path)}`, decided '
        'by the extent family with run classes. -/\n')
    print(f'{len(rows)} machines in {len(parts)} parts', file=sys.stderr)


if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--search':
        from multiprocessing import Pool
        rows = [tuple(l.split()[:2]) for l in open(args[1])
                if '_' in l.split()[0] and not l.startswith('#')]
        with Pool(int(args[2]) if len(args) > 2 else 4) as pool:
            for line in pool.imap_unordered(search, rows, chunksize=1):
                print(line, flush=True)
    elif args and args[0] == '--emit':
        emit(args[1], args[2], int(args[3]) if len(args) > 3 else 400000)
    elif args and args[0] == '--test':
        rows = pass_rows(args[1])[:int(args[2]) if len(args) > 2 else None]
        rows = [(f'r{i}', *r) for i, r in enumerate(rows)]
        print(extcert.lean_module('ExtentRunTest', rows, 'Scratch checks of run classes.'), end='')
    else:
        print(search((args[0], args[1])))
