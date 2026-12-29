#!/usr/bin/env python3
"""The extent family with the tail language as its classes, the language read off every tail up to
a length rather than a sample.

Notes: ../targets/4x2-tails.md. tailcert.py (../targets/4x2-toprun.md section 8) reads the Nerode
rows of the tail language off a breadth-first sample of N and 2N tails and trusts them up to the
length where the two samples hold the same number of words; on the sides of category c of
../data/4x2-toprun-open.tsv that length is 5 to 14 and no DFA comes out. Here the tails of up to L
cells are closed exhaustively instead: the least set holding the blank word that is closed under
taking the tail and under visits from left-entered states, where a visit whose word comes back
longer than L is dropped. Visits on tails almost never shrink their word, so the counts well below
L are those of the whole language. The rows are tailcert.nerode's on these words at L - 2, for
d = 1, 2, ...; a DFA is kept only if its language has exactly the closure's number of words at
every length up to L - 2. On three sides the language has 42 classes, with a top window of 11 or
12 cells that the deep part constrains, which no sample up to 14 cells could show.

The certificates are plain Extent and ExtentLex certificates, checked by Extent.check: whether the
DFA is the tail language does not matter to the kernel, which checks that its classes are closed
under tails and visits.

python3 tailccert.py SPEC SIDE L               the DFA and the search on one side
python3 tailccert.py --search FILE [PROCS]     every row of FILE (machine, side, L); PASS lines
                                               are rows of the pass list
python3 tailccert.py --emit FILE LEANROOT      Lean modules Generated/ExtentTailC/Part<i>.lean,
                                               for `lake build ExtentTailCBatch`
python3 tailccert.py --proved FILE             the proved list for `enum emit ... proved=`

Rows of the pass list are tailcert.py's: extcert.py's eight columns (machine, side, K, DFA rows, R,
weights, vw, sim), then the family, the cycler window, the number of classes, the length the
closure ran to, d, and the seconds of the search.
"""
import sys, os, time, signal, collections
import extcert as E
import lexcert as LX
import tailcert as TC
from walkabs import table, mirror

E.STEPS = 20000
NS = 'ExtentTailC'

# ---------------------------------------------------------------- the tails, exhaustively

def closure(spec, side, L, steps=100000):
    """every tail of up to L cells: the least set holding the blank word, closed under taking the
    tail and under visits from left-entered states (a visit that does not come back within
    `steps`, or comes back with more than L cells, adds nothing)"""
    T, _ = table(mirror(spec) if side == 'R' else spec)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    S = {()}; todo = [()]
    while todo:
        u = todo.pop()
        for q in lent:
            r, v = E.run_visit(T, u, q, steps)
            if v is None or len(v) > L: continue
            for i in range(len(v) + 1):
                w = E.norm(v[i:])
                if w in S: break     # S is closed under tails: so are the shorter ones
                S.add(w); todo.append(w)
    return S


def counts(dfa, R, L):
    """the number of words of each length 1 .. L whose class is in R (the far end nonblank)"""
    dist = collections.Counter({dfa[0][1]: 1}); out = []
    for k in range(1, L + 1):
        out.append(sum(c for l, c in dist.items() if l in R))
        nd = collections.Counter()
        for l, c in dist.items():
            for x in (0, 1): nd[dfa[l][x]] += c
        dist = nd
    return out


def tail_dfas(spec, side, L, dmax=16):
    """(d, dfa, R) for every d whose Nerode rows at L - 2 make a DFA with the closure's counts"""
    S = closure(spec, side, L)
    c = collections.Counter(len(t) for t in S)
    exact = [c[k] for k in range(1, L - 1)]
    seen = set()
    for d in range(1, dmax + 1):
        if L - 2 - d < 6: break
        r = TC.nerode(S, L - 2, d)
        if r is None: continue
        dfa, R = r
        if counts(dfa, R, L - 2) != exact or (dfa, R) in seen: continue
        seen.add((dfa, R))
        yield d, dfa, R

# ---------------------------------------------------------------- search

CFG = [(5, 3, None, 'extent'), (5, 5, None, 'extent'), (7, 7, None, 'extent'), (3, 3, None, 'extent'),
       (9, 9, None, 'extent'), (5, 5, 'ones', 'extent'), (5, 5, 'zeros', 'extent'),
       (7, 7, 'zeros', 'lex'), (7, 7, 'ones', 'lex')]


def search(spec, side, L, limit=60, budget=900):
    t0 = time.time()
    signal.signal(signal.SIGALRM, TC._alarm)
    seen = []
    for d, dfa, R in tail_dfas(spec, side, L):
        for win in TC.WINS:
            E.WIN = win
            for K, sim, wt, fam in CFG:
                if time.time() - t0 > budget:
                    return 'FAIL\t%s\t%s\t%s' % (spec, side, ' | '.join(seen + ['budget']))
                signal.alarm(limit); t1 = time.time()
                try:
                    r, M = TC.run(spec, side, K, dfa, R, wt, fam, sim)
                except E.Fail as e: r = str(e)
                except TimeoutError: r = 'timeout'
                finally: signal.alarm(0)
                if r == 'pass':
                    return '\t'.join(['PASS', spec, side, str(K), repr(dfa).replace(' ', ''),
                                      repr(sorted(R)).replace(' ', ''), wt or '-',
                                      'vw' if wt and fam == 'extent' else '-', str(sim), fam, str(win),
                                      str(len(dfa)), str(L), str(d), '%.1f' % (time.time() - t1)])
                seen.append('d%d/c%d/w%d/%d/%d/%s/%s: %s' % (d, len(dfa), win, K, sim, wt or '-', fam, r[:50]))
    return 'FAIL\t%s\t%s\t%s' % (spec, side, ' | '.join(seen) or 'no DFA')


def _search_line(row):
    return search(row[0], row[1], int(row[2]))

# ---------------------------------------------------------------- Lean

def emit(path, root, budget=400000):
    rows = TC.pass_rows(path)
    ents = [TC.entry(r, f't{i + 1}') for i, r in enumerate(rows)]
    d = os.path.join(root, 'Generated', NS)
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(d): os.remove(os.path.join(d, f))
    parts = []
    for j, g in enumerate(TC.groups([len(e) for e in ents], budget)):
        part = f'Part{j}'
        parts.append(part)
        doc = (f'Emitted by `decidability/docket4x2/tailccert.py --emit` from rows {g[0] + 1} to '
               f'{g[-1] + 1} of `decidability/data/{os.path.basename(path)}`:\n'
               'the extent family, with the classes of the tail language read off every tail up to a '
               'length, decides each machine, its certificate checked in the kernel.')
        body = '\n'.join(['import Utmost.Extent', 'import Utmost.ExtentLex', '', '/-!', doc, '-/', '',
                          'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
                          f'namespace Generated.{NS}.{part}', '', 'open Utmost', '']
                         + [ents[i] for i in g] + [f'end Generated.{NS}.{part}']) + '\n'
        open(os.path.join(d, part + '.lean'), 'w').write(body)
    open(os.path.join(root, 'Generated', NS + '.lean'), 'w').write(
        ''.join(f'import Generated.{NS}.{p}\n' for p in parts) +
        f'\n/-! The {len(rows)} sides of `decidability/data/{os.path.basename(path)}`, decided '
        'by the extent family with the tail language as its classes. -/\n')
    print(f'{len(rows)} sides in {len(parts)} parts', file=sys.stderr)


def proved(path, budget=400000):
    rows = TC.pass_rows(path)
    ents = [TC.entry(r, f't{i + 1}') for i, r in enumerate(rows)]
    name = os.path.basename(path)
    print(f'# The machines of `{name}` as theorems for `enum emit … proved=`: the modules\n'
          f'# are those `tailccert.py --emit decidability/data/{name} lean` writes, the theorems\n'
          f'# `Generated.{NS}.Part<p>.t<i>_decided`.')
    seen = set()
    for j, g in enumerate(TC.groups([len(e) for e in ents], budget)):
        mod = f'Generated.{NS}.Part{j}'
        for i in g:
            spec, fam = rows[i][0], rows[i][8]
            if spec in seen: continue
            seen.add(spec)
            r = f'{mod}.t{i + 1}'
            fm = 'Extent' if fam == 'extent' else 'ExtentLex'
            print('\t'.join([spec, f'Utmost.{fm}.decide {r} {r}_cert {r}_check', f'{r}_decided', mod]))


if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--search':
        from multiprocessing import Pool
        rows = [tuple(l.split()[:3]) for l in open(args[1])
                if l.strip() and '_' in l.split()[0] and not l.startswith('#')]
        with Pool(int(args[2]) if len(args) > 2 else 4) as pool:
            for line in pool.imap_unordered(_search_line, rows, chunksize=1):
                print(line, flush=True)
    elif args and args[0] == '--emit':
        emit(args[1], args[2])
    elif args and args[0] == '--proved':
        proved(args[1])
    else:
        print(search(args[0], args[1], int(args[2])))
