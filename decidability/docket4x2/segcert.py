#!/usr/bin/env python3
"""The extent family with top-run classes: certificates for `ExtentSegBatch`.

Notes: ../targets/4x2-twoseg.md. That lane set out to give Extent (lean/Utmost/Extent.lean)
two-segment abstract words, a class for the region a visit touched and one for the untouched
deep part, and found (section 1) that any such table is matched step for step by Extent with
a reverse DFA that refines the two-segment languages, so the Lean side needs no new family:
a certificate is an Extent certificate with a generated DFA. The classes here are the ones
that took a hole: run classes, `runs_dfa2(rf, rn, c)` of twoseg/runs.py, the word read from
its far end as a list of runs (symbol, length exact below c, then the parity past it), kept
whole up to rf + rn runs and otherwise only its first rf and last rn. The last runs read are
the ones nearest the head, so `runs_dfa2(0, 1, 1)` (seven classes) is: the blank word, or the
symbol and length parity of the run on top, and whether it is the only run. Each is tried
alone and in a product with the side's tail language (tailcert.tail_dfa).

python3 segcert.py --search FILE [FAMS]      both sides of every machine of FILE; PASS lines are
                                             rows of the pass list. FAMS: rf.rn.c,... (default
                                             0.1.1,0.1.2,0.2.2)
python3 segcert.py --emit FILE LEANROOT      Lean modules Generated/ExtentSeg/Part<i>.lean, for
                                             `lake build ExtentSegBatch`
python3 segcert.py --proved FILE             the proved list for `enum emit ... proved=`

Rows of the pass list: extcert.py's eight columns (machine, side, K, DFA rows, R, weights, vw,
sim), then the run family, whether it is alone or times the tail language, and the number of
classes.
"""
import sys, os, time, signal
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'twoseg'))
import extcert as E
import tailcert as TC
from walkabs import mirror
from prod import product
from runs import runs_dfa2

NS = 'ExtentSeg'
LIMIT = 5


def _alarm(*a): raise TimeoutError


def search(spec, side, fams):
    signal.signal(signal.SIGALRM, _alarm)
    got = TC.tail_dfa(spec, side)
    sp = mirror(spec) if side == 'R' else spec
    for fam in fams:
        C = runs_dfa2(*fam)[0]
        opts = [('alone', C, None)]
        if got is not None:
            X, Rx, _ = product(got[0], sorted(got[1]), C)
            opts.append(('tail', X, frozenset(Rx)))
        for how, X, R in opts:
            for K in (2, 3):
                for sim in (0, K):
                    signal.alarm(LIMIT)
                    try: r, M = E.analyze(sp, K, X, R, strata=True, sim=sim)
                    except TimeoutError: r = 'timeout'
                    except (RecursionError, AssertionError, KeyError) as e: r = type(e).__name__
                    finally: signal.alarm(0)
                    if r == 'pass':
                        return '\t'.join(['PASS', spec, side, str(K), repr(X).replace(' ', ''),
                                          repr(sorted(R)).replace(' ', '') if R is not None else 'all',
                                          '-', '-', str(sim), 'runs%d.%d.%d' % fam, how, str(len(X))])
    return f'FAIL\t{spec}\t{side}'

# ---------------------------------------------------------------- Lean


def pass_rows(path):
    return [E.parse_row(line.rstrip('\n').split('\t')[:8]) for line in open(path)
            if line.strip() and not line.startswith('#') and not line.startswith('machine')]


def entry(row, name):
    spec, side, K, dfa, R, wt, vw, sim = row
    return E.lean_entry(spec, side, K, name, dfa, R, wt, vw, sim)


def emit(path, root, budget=400000):
    rows = pass_rows(path)
    ents = [entry(r, f't{i + 1}') for i, r in enumerate(rows)]
    d = os.path.join(root, 'Generated', NS)
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(d): os.remove(os.path.join(d, f))
    parts = []
    for j, g in enumerate(TC.groups([len(e) for e in ents], budget)):
        part = f'Part{j}'
        parts.append(part)
        doc = (f'Emitted by `decidability/docket4x2/segcert.py --emit` from rows {g[0] + 1} to '
               f'{g[-1] + 1} of `decidability/data/{os.path.basename(path)}`:\n'
               'the extent family, with run classes of the word as its classes, decides each '
               'machine, its certificate checked in the kernel.')
        body = '\n'.join(['import Utmost.Extent', '', '/-!', doc, '-/', '',
                          'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
                          f'namespace Generated.{NS}.{part}', '', 'open Utmost', '']
                         + [ents[i] for i in g] + [f'end Generated.{NS}.{part}']) + '\n'
        open(os.path.join(d, part + '.lean'), 'w').write(body)
    open(os.path.join(root, 'Generated', NS + '.lean'), 'w').write(
        ''.join(f'import Generated.{NS}.{p}\n' for p in parts) +
        f'\n/-! The {len(rows)} sides of `decidability/data/{os.path.basename(path)}`, decided '
        'by the extent family with run classes. -/\n')
    print(f'{len(rows)} sides in {len(parts)} parts', file=sys.stderr)


def proved(path, budget=400000):
    rows = pass_rows(path)
    ents = [entry(r, f't{i + 1}') for i, r in enumerate(rows)]
    name = os.path.basename(path)
    print(f'# The machines of `{name}` as theorems for `enum emit … proved=`: the modules\n'
          f'# are those `segcert.py --emit decidability/data/{name} lean` writes, the theorems\n'
          f'# `Generated.{NS}.Part<p>.t<i>_decided`.')
    seen = set()
    for j, g in enumerate(TC.groups([len(e) for e in ents], budget)):
        mod = f'Generated.{NS}.Part{j}'
        for i in g:
            spec = rows[i][0]
            if spec in seen: continue
            seen.add(spec)
            r = f'{mod}.t{i + 1}'
            print('\t'.join([spec, f'Utmost.Extent.decide {r} {r}_cert {r}_check', f'{r}_decided', mod]))


if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--search':
        fams = [tuple(map(int, a.split('.'))) for a in
                (args[2] if len(args) > 2 else '0.1.1,0.1.2,0.2.2').split(',')]
        for l in open(args[1]):
            if not l.strip() or l.startswith('#') or '_' not in l.split()[0]: continue
            for s in 'LR':
                print(search(l.split()[0], s, fams), flush=True)
    elif args and args[0] == '--emit':
        emit(args[1], args[2])
    elif args and args[0] == '--proved':
        proved(args[1])
    else:
        print(__doc__)
