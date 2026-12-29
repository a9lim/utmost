#!/usr/bin/env python3
"""The extent family with calls that need only not raise the measure, and a stop at a nested repeat.

Notes: ../targets/4x2-repeat.md. Extent (extcert.py, Utmost/Extent.lean) requires every sub-visit in
the same stratum to lower the measure ext * B + pot of visits. Here it need only not raise it: the
two edge weights of Machine.potential lose their + 1, so a cycle of calls of weight 0 is allowed.
Along a chain of nested calls whose measure never falls the extent is bounded, so some (state, word)
pair comes back one cell deeper, a nested repeat, from which the run never returns and never halts;
Utmost/ExtentRep.lean proves this and its decider stops there. The certificate is Extent's
(lean_cert), checked by ExtentRep.check, which is Extent.check with <= in muOK and 0 < B.

python3 repcert.py SPEC SIDE                 the search on one side
python3 repcert.py --search FILE [PROCS]     both sides of every machine of FILE; PASS lines are
                                             rows of the pass list
python3 repcert.py --emit FILE LEANROOT      Lean modules Generated/ExtentRep/Part<i>.lean, for
                                             `lake build ExtentRepBatch`
python3 repcert.py --proved FILE             the proved list for `enum emit ... proved=`

Rows of the pass list: extcert.py's eight columns (machine, side, K, DFA rows, R, weights, vw, sim),
then the source of the classes (tail: tailcert.tail_dfa; cand: extcert.candidates), the cycler
window, the number of classes and the seconds of the search.
"""
import sys, os, time, signal, inspect, textwrap
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import extcert as E
import tailcert as TC
import esccert as ES
from walkabs import mirror

E.STEPS = 20000
NS = 'ExtentRep'

_src = textwrap.dedent(inspect.getsource(E.Machine.potential))
for _a in ('(g1 - 1) * B + 1', '(ext(f2[0]) - self.lo(f)) * B + 1'):
    assert _src.count(_a) == 1, _a
    _src = _src.replace(_a, _a[:-4])
_ns = dict(E.__dict__)
exec(_src, _ns)


class RM(E.Machine):
    """Extent's analysis with non-strict call edges"""
    potential = _ns['potential']


def run(spec, side, K, dfa, R, wt, vw, sim):
    M = RM(mirror(spec) if side == 'R' else spec, K, dfa=dfa, R=R, strata=True, wt=wt, vw=vw, sim=sim)
    return M.analyze(), M

# ---------------------------------------------------------------- search

WEIGHTS = [(None, False), ('zeros', True), ('ones', True)]
LIMIT = 20


def _alarm(*a): raise TimeoutError


def search(spec, side, budget=90):
    signal.signal(signal.SIGALRM, _alarm)
    t0 = time.time()
    seen = []
    try:
        for src, dfa, R in ES.classes(spec, side):
            for win in (8, 20):
                E.WIN = win
                for K in (3, 5, 7):
                    for wt, vw in WEIGHTS:
                        if time.time() - t0 > budget: raise StopIteration
                        sim = K if src == 'tail' else 0
                        signal.alarm(LIMIT)
                        try:
                            r, M = run(spec, side, K, dfa, R, wt, vw, sim)
                        except E.Fail as e: r = str(e)
                        except TimeoutError: r = 'timeout'
                        except (RecursionError, AssertionError, KeyError) as e: r = type(e).__name__
                        finally: signal.alarm(0)
                        if r == 'pass':
                            return '\t'.join(['PASS', spec, side, str(K), repr(dfa).replace(' ', ''),
                                              repr(sorted(R)).replace(' ', '') if R is not None else 'all',
                                              wt or '-', 'vw' if vw else '-', str(sim), src, str(win),
                                              str(len(dfa)), '%.1f' % (time.time() - t0)])
                        seen.append('%s/w%d/%d/%s: %s' % (src, win, K, wt or '-', r[:40]))
    except (StopIteration, TimeoutError):
        seen.append('budget')
    except Exception as e:
        seen.append(type(e).__name__)
    return 'FAIL\t%s\t%s\t%s' % (spec, side, ' | '.join(seen[-4:]) or 'no classes')


def _search_line(row):
    return search(*row)

# ---------------------------------------------------------------- Lean

def pass_rows(path):
    rows = []
    for line in open(path):
        if line.startswith('#') or line.startswith('machine') or not line.strip(): continue
        f = line.rstrip('\n').split('\t')
        rows.append(E.parse_row(f[:8]) + (int(f[9]),))
    return rows


def entry(row, name):
    from walkcert import lean_tm
    spec, side, K, dfa, R, wt, vw, sim, win = row
    E.WIN = win
    r, M = run(spec, side, K, dfa, R, wt, vw, sim)
    assert r == 'pass', (spec, side, K, r)
    return '\n\n'.join([
        lean_tm(spec, name), E.lean_cert(M, side, name + '_cert'),
        f'theorem {name}_check : ExtentRep.check {name} {name}_cert = true := by decide +kernel',
        f'theorem {name}_decided : MachineDecidedBy {name} (ExtentRep.decide {name} {name}_cert {name}_check) :=\n'
        f'  ExtentRep.decided {name}_check']) + '\n'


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
        doc = (f'Emitted by `decidability/docket4x2/repcert.py --emit` from rows {g[0] + 1} to '
               f'{g[-1] + 1} of `decidability/data/{os.path.basename(path)}`:\n'
               'the extent family with calls that need only not raise the measure, and a stop at a '
               'nested repeat, decides each machine, its certificate checked in the kernel.')
        body = '\n'.join(['import Utmost.ExtentRep', '', '/-!', doc, '-/', '',
                          'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
                          f'namespace Generated.{NS}.{part}', '', 'open Utmost', '']
                         + [ents[i] for i in g] + [f'end Generated.{NS}.{part}']) + '\n'
        open(os.path.join(d, part + '.lean'), 'w').write(body)
    open(os.path.join(root, 'Generated', NS + '.lean'), 'w').write(
        ''.join(f'import Generated.{NS}.{p}\n' for p in parts) +
        f'\n/-! The {len(rows)} sides of `decidability/data/{os.path.basename(path)}`, decided '
        'by the extent family with non-strict calls and a stop at a nested repeat. -/\n')
    print(f'{len(rows)} sides in {len(parts)} parts', file=sys.stderr)


def proved(path, budget=400000):
    rows = pass_rows(path)
    ents = [entry(r, f't{i + 1}') for i, r in enumerate(rows)]
    name = os.path.basename(path)
    print(f'# The machines of `{name}` as theorems for `enum emit … proved=`: the modules\n'
          f'# are those `repcert.py --emit decidability/data/{name} lean` writes, the theorems\n'
          f'# `Generated.{NS}.Part<p>.t<i>_decided`.')
    seen = set()
    for j, g in enumerate(TC.groups([len(e) for e in ents], budget)):
        mod = f'Generated.{NS}.Part{j}'
        for i in g:
            spec = rows[i][0]
            if spec in seen: continue
            seen.add(spec)
            r = f'{mod}.t{i + 1}'
            print('\t'.join([spec, f'Utmost.ExtentRep.decide {r} {r}_cert {r}_check', f'{r}_decided', mod]))


if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--search':
        from multiprocessing import Pool
        rows = [(l.split()[0], s) for l in open(args[1])
                if l.strip() and not l.startswith('#') and '_' in l.split()[0] for s in 'LR']
        with Pool(int(args[2]) if len(args) > 2 else 4) as pool:
            for line in pool.imap_unordered(_search_line, rows, chunksize=1):
                print(line, flush=True)
    elif args and args[0] == '--emit':
        emit(args[1], args[2])
    elif args and args[0] == '--proved':
        proved(args[1])
    else:
        print(search(args[0], args[1]))
