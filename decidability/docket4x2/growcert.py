#!/usr/bin/env python3
"""The extent family (lean/Utmost/Extent.lean) with classes learnt from how much visits grow.

Notes: ../targets/4x2-toprun.md. On the sides of ../data/4x2-tailsfree-pass.tsv the walk family's W
and A pass with the tails left free, and what is missing is that a visit on a tail ends. Extent's
V' measures a visit by (stratum, ext * B + pot): a sub-visit after the word grew is paid by `pot`
when the table bounds the growth. On many of these sides the real growth before a later sub-visit
is 0 or 1, but the table's bound is none: a cell that makes two sub-visits, the second on what the
first left, composes their bounds, and a cycle of keys through such a cell compounds any positive
bound to the cap. The classes extcert learns (`learn_dfa`, RPNI over the suffixes of sampled
tails) label a suffix by the states its visits come back in, so they cannot tell a word on which
a visit grows from one on which it does not. Here the label is, for each left-entered state, the
state the visit comes back in and how much the word grows (`learn`); the rest is extcert's.

python3 growcert.py SPEC SIDE                     the search on one side
python3 growcert.py --search FILE [PROCS] > out   every side of FILE (machine, side per line);
                                                  PASS lines are rows of the pass list
python3 growcert.py --emit FILE LEANROOT [BUDGET] Lean modules Generated/ExtentGrow/Part<i>.lean,
                                                  for `lake build ExtentGrowBatch`
python3 growcert.py --proved FILE [BUDGET]        the proved list for `enum emit ... proved=`

Rows of the pass list are extcert.py's (machine, side, K, DFA rows, R, weights, vw, sim), then
the sample size and the seconds the search took. The certificates are plain Extent
certificates: `Extent.decided` needs no new Lean.
"""
import sys, os, time, signal
import extcert
from extcert import Machine, Fail, norm, run_visit, compat, join
from walkabs import mirror, table


def learn(T, lent, tails, cap=4):
    """a reverse DFA and its classes but the dead one, as extcert.learn_dfa, with each suffix of
    the tails labelled by (state come back in, growth of the word, capped) for every
    left-entered state"""
    S = set()
    for t in tails:
        for i in range(len(t) + 1): S.add(norm(t[i:]))
    S = sorted(S, key=lambda u: (len(u), u))

    def lab1(u):
        out = []
        for q in lent:
            r, v = run_visit(T, u, q)
            out.append((r, '-' if v is None else min(cap, len(v) - len(u))))
        return tuple(out)
    idx = {u: i for i, u in enumerate(S)}
    lab = {idx[u]: lab1(u) for u in S}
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


def _alarm(*a): raise TimeoutError


def search(spec, side, Ns=(300,), Ks=(3, 5), limit=6):
    """the first candidate that passes: (row fields, seconds) or (None, verdicts)"""
    signal.signal(signal.SIGALRM, _alarm)
    sp = mirror(spec) if side == 'R' else spec
    T, m = table(sp)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    t0 = time.time(); verdicts = []
    for N in Ns:
        tails = extcert.sample_tails(T, lent, N=N, maxlen=30)
        dfa, R = learn(T, lent, tails)
        for K in Ks:
            for sim in (3, 0):
                for wt in (None, 'zeros', 'ones'):
                    signal.alarm(limit)
                    try:
                        r = Machine(sp, K, dfa=dfa, R=R, strata=True, sim=sim, wt=wt,
                                    vw=wt is not None).analyze()
                    except Fail as e: r = str(e)
                    except TimeoutError: r = 'timeout'
                    finally: signal.alarm(0)
                    if r == 'pass':
                        return [spec, side, str(K), repr(dfa).replace(' ', ''),
                                repr(sorted(R)).replace(' ', ''), wt or '-',
                                'vw' if wt else '-', str(sim) if sim else '-', str(N),
                                '%.0f' % (time.time() - t0)], None
                    verdicts.append(r)
    return None, verdicts


def _search_line(row):
    spec, side = row
    try:
        f, v = search(spec, side)
    except Exception as e:
        return 'ERR\t%s\t%s\t%r' % (spec, side, e)
    if f: return 'PASS\t' + '\t'.join(f)
    from collections import Counter
    return 'FAIL\t%s\t%s\t%s' % (spec, side, dict(Counter(x[:60] for x in v)))


# ---------------------------------------------------------------- Lean

def pass_rows(path):
    rows = []
    for line in open(path):
        if line.startswith('#') or line.startswith('machine'): continue
        f = line.rstrip('\n').split('\t')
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
    return [extcert.lean_entry(spec, side, K, f'g{i + 1}', dfa, R, wt, vw, sim)
            for i, (spec, side, K, dfa, R, wt, vw, sim) in enumerate(pass_rows(path))]


def emit(path, root, budget=400000):
    rows = pass_rows(path)
    ents = entries(path)
    d = os.path.join(root, 'Generated', 'ExtentGrow')
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(d): os.remove(os.path.join(d, f))
    parts = []
    for j, g in enumerate(groups([len(e) for e in ents], budget)):
        part = f'Part{j}'
        parts.append(part)
        doc = (f'Emitted by `decidability/docket4x2/growcert.py --emit` from rows {g[0] + 1} to '
               f'{g[-1] + 1} of `decidability/data/{os.path.basename(path)}`:\n'
               'the extent family with classes learnt from how much visits grow decides each '
               'machine, its certificate checked in the kernel.')
        body = '\n'.join(['import Utmost.Extent', '', '/-!', doc, '-/', '',
                          'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
                          f'namespace Generated.ExtentGrow.{part}', '', 'open Utmost', '']
                         + [ents[i] for i in g] + [f'end Generated.ExtentGrow.{part}']) + '\n'
        open(os.path.join(d, part + '.lean'), 'w').write(body)
    open(os.path.join(root, 'Generated', 'ExtentGrow.lean'), 'w').write(
        ''.join(f'import Generated.ExtentGrow.{p}\n' for p in parts) +
        f'\n/-! The {len(rows)} machines of `decidability/data/{os.path.basename(path)}`, decided '
        'by the extent family with classes learnt from how much visits grow. -/\n')
    print(f'{len(rows)} machines in {len(parts)} parts', file=sys.stderr)


def proved(path, budget=400000):
    """the theorems of the emitted modules, one machine a line, for the class run's proved="""
    rows = pass_rows(path)
    ents = entries(path)
    name = os.path.basename(path)
    print(f'# The machines of `{name}` as theorems for `enum emit … proved=`: the modules\n'
          f'# are those `growcert.py --emit decidability/data/{name} lean` writes, the theorems\n'
          '# `Generated.ExtentGrow.Part<p>.g<i>_decided`.')
    seen = set()
    for j, g in enumerate(groups([len(e) for e in ents], budget)):
        mod = f'Generated.ExtentGrow.Part{j}'
        for i in g:
            if rows[i][0] in seen: continue
            seen.add(rows[i][0])
            r = f'{mod}.g{i + 1}'
            print('\t'.join([rows[i][0], f'Utmost.Extent.decide {r} {r}_cert {r}_check',
                             f'{r}_decided', mod]))


if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--search':
        from multiprocessing import Pool
        rows = [tuple(l.split()[:2]) for l in open(args[1])
                if l.strip() and '_' in l.split()[0] and not l.startswith('#')]
        with Pool(int(args[2]) if len(args) > 2 else 4) as pool:
            for line in pool.imap_unordered(_search_line, rows, chunksize=1):
                print(line, flush=True)
    elif args and args[0] == '--emit':
        emit(args[1], args[2], int(args[3]) if len(args) > 3 else 400000)
    elif args and args[0] == '--proved':
        proved(args[1], int(args[2]) if len(args) > 2 else 400000)
    else:
        print(search(args[0], args[1]))
