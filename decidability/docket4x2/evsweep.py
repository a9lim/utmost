#!/usr/bin/env python3
"""evsweep: try refinements of the side automata on a list of machines.

    evsweep.py MACHINES OUTDIR [--jobs J] [--tlimit S] [--set NAME ...]

For each machine of MACHINES (one a line) and each refinement set NAME in turn
(the sets are below), until one gives a rank, it runs

    utmost rank MACHINE --refine P1 [--refine P2 ...] --time-limit S --threads 1
                --certs-out OUTDIR/certs/MACHINE.txt

and writes one line a try to OUTDIR/log.tsv: machine, set, OK/NO, seconds,
what the search said. A machine with an OK line in log.tsv already is skipped,
so the sweep can be rerun with more sets. `cat OUTDIR/certs/*.txt` is a
`--certs` file, and

    evsweep.py --emit CERTS PROVED ROOT [TAILPASS]

writes the Lean of such a file (as `refine.py --emit` does, under
`Generated.M4N2Everywhere`, with the root `ROOT/EverywhereBatch.lean`). With
TAILPASS, a pass file of `tailcert.py --search` (rows without the PASS field),
its sides go in too, as extent certificates under `Generated.M4N2EverywhereTail`
(`tailcert.py`'s entries, in its own namespace so as not to meet the T lane's
`Generated.ExtentTail`), their theorems appended to PROVED.

The sets (4x2-everywhere.md, section 2): an alternating stretch `(10)^k` is
walled by two equal neighbours, so the side automata that know the nearest cell
of the half-tape beyond the cell they read (`near`) are often enough; `near2`
knows the two nearest cells; `nearL`/`nearR` one side only; `mark11` adds
whether a `11` has been seen; `tc*` take the closed set from the machine's
translated cyclers (`evtc.py`, `--closed`) in place of a learnt one.
"""
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
UTMOST = os.environ.get('UTMOST', os.path.join(ROOT, 'target', 'release', 'utmost'))

SETS = {
    'near': ['A:.*1[0]1.*'],
    'near2': ['A:.*1[0]1.*', 'A:.*1.[0].1.*'],
    'nearL': ['A:.*1[0]'],
    'nearR': ['A:[0]1.*'],
    'mark11': ['A:.*1[0]1.*', 'A:.*11.*[0]'],
    'mark11R': ['A:.*1[0]1.*', 'A:[0].*11.*'],
    'mark00': ['A:.*1[0]1.*', 'A:.*00.*[0]', 'A:[0].*00.*'],
    'alt': ['A:(10)*[0](01)*'],
    'altnear': ['A:.*1[0]1.*', 'A:(10)*[0](01)*'],
    # closed sets from translated cyclers (evtc.py), with refinements on top
    'tc': [],
    'tcnear': ['A:.*1[0]1.*'],
    'tcnear2': ['A:.*1[0]1.*', 'A:.*1.[0].1.*'],
    'tcmark11': ['A:.*1[0]1.*', 'A:.*11.*[0]', 'A:[0].*11.*'],
    'tcmark00': ['A:.*1[0]1.*', 'A:.*00.*[0]', 'A:[0].*00.*'],
    'near3': ['A:.*1[0]1.*', 'A:.*1.[0].1.*', 'A:.*1..[0]..1.*'],
    'near2nb': ['A:.*1[0]1.*', 'A:.*1.[0].1.*', 'A:1.*[0].*1'],
    # the machine's own commonest periodic blocks (refine.py --blocks) on
    # both sides, times the nearest cell(s); with tc, over the evtc closed set
    'blk': ['A:.*1[0]1.*'],
    'blk2': ['A:.*1[0]1.*', 'A:.*1.[0].1.*'],
    'tcblk': ['A:.*1[0]1.*'],
}

BLK_CACHE = {}


def block_patterns(m):
    if m not in BLK_CACHE:
        sys.path.insert(0, HERE)
        import refine
        bl = refine.blocks(m)[:2]
        BLK_CACHE[m] = ['A:(%s)*[0](%s)*' % (u[::-1], u) for u in bl]
    return BLK_CACHE[m]

TC_CACHE = {}


def tc_patterns(m):
    if m not in TC_CACHE:
        sys.path.insert(0, HERE)
        import evtc
        TC_CACHE[m] = evtc.collect(m)
    return TC_CACHE[m]


def done(log):
    ok = set()
    if os.path.exists(log):
        for l in open(log):
            f = l.rstrip('\n').split('\t')
            if len(f) > 2 and f[2] == 'OK':
                ok.add(f[0])
    return ok


def one(m, sets, out, tlimit):
    lines = []
    for s in sets:
        args = [UTMOST, 'rank', m]
        for p in SETS[s]:
            args += ['--refine', p]
        if s.startswith('tc'):
            for p in tc_patterns(m):
                args += ['--closed', p]
        if 'blk' in s:
            for p in block_patterns(m):
                args += ['--refine', p]
        args += ['--time-limit', str(tlimit), '--threads', '1',
                 '--certs-out', os.path.join(out, 'certs', m + '.txt')]
        t0 = time.time()
        try:
            r = subprocess.run(args, capture_output=True, text=True, timeout=tlimit * 2 + 30)
            txt = r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            txt = 'TIMEOUT'
        dt = time.time() - t0
        said = [l for l in txt.splitlines() if 'rank found' in l or 'NO RANK' in l or 'error' in l]
        said = said[0] if said else txt.strip().splitlines()[-1] if txt.strip() else ''
        ok = 'rank found and checked' in txt
        line = '%s\t%s\t%s\t%.1f\t%s' % (m, s, 'OK' if ok else 'NO', dt, said)
        lines.append(line)
        with open(os.path.join(out, 'log.tsv'), 'a') as f:
            f.write(line + '\n')
        if ok:
            break
    return lines


def emit_tail(path, root, budget=400000):
    """The sides of PATH as Generated/M4N2EverywhereTail/Part<j>.lean; returns the proved rows."""
    sys.path.insert(0, HERE)
    import tailcert as TC
    rows = TC.pass_rows(path)
    ents = [TC.entry(r, 't%d' % (i + 1)) for i, r in enumerate(rows)]
    d = os.path.join(root, 'Generated', 'M4N2EverywhereTail')
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(d):
        os.remove(os.path.join(d, f))
    out, mods, seen = [], [], set()
    for j, g in enumerate(TC.groups([len(e) for e in ents], budget)):
        mod = 'Generated.M4N2EverywhereTail.Part%d' % j
        mods.append(mod)
        doc = ('Emitted by `decidability/docket4x2/evsweep.py --emit` from rows %d to %d of\n'
               '`decidability/data/%s`: the extent family, with the tail language as its\n'
               'classes (`tailcert.py`), decides each machine, its certificate checked in the kernel.'
               % (g[0] + 1, g[-1] + 1, os.path.basename(path)))
        body = '\n'.join(['import Utmost.Extent', 'import Utmost.ExtentLex', '', '/-!', doc, '-/', '',
                          'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
                          'namespace %s' % mod, '', 'open Utmost', '']
                         + [ents[i] for i in g] + ['end %s' % mod]) + '\n'
        open(os.path.join(d, 'Part%d.lean' % j), 'w').write(body)
        for i in g:
            spec, fam = rows[i][0], rows[i][8]
            if spec in seen:
                continue
            seen.add(spec)
            r = '%s.t%d' % (mod, i + 1)
            fm = 'Extent' if fam == 'extent' else 'ExtentLex'
            out.append('\t'.join([spec, 'Utmost.%s.decide %s %s_cert %s_check' % (fm, r, r, r),
                                  '%s_decided' % r, mod]))
    return out, mods


def emit(certs, proved, root, tail=None):
    """Split modules of every certificate of CERTS under ROOT/Generated/M4N2Everywhere,
    their theorems listed in PROVED, and ROOT/EverywhereBatch.lean importing them; with
    TAIL, its sides under ROOT/Generated/M4N2EverywhereTail as well."""
    subprocess.run([UTMOST, 'rank', '4', '2', '--certs', certs, '--split-out', proved,
                    '--lean', 'Generated.M4N2Everywhere', '--lean-root', root], check=True,
                   stdout=subprocess.DEVNULL)
    mods = [l.split('\t')[3].strip() for l in open(proved) if l.strip() and not l.startswith('#')]
    if tail:
        rows, tmods = emit_tail(tail, root)
        with open(proved, 'a') as f:
            for r in rows:
                f.write(r + '\n')
        mods += tmods
    with open(os.path.join(root, 'EverywhereBatch.lean'), 'w') as f:
        for m in mods:
            f.write('import %s\n' % m)
        f.write('\n/-!\nRoot of the Lake target `EverywhereBatch`: the holes of\n'
                '`decidability/data/4x2-everywhere-certs.txt`, each decided by a closed set and a rank\n'
                '(`Utmost/Rank.lean`) over side automata refined by small patterns or a closed set\n'
                'built from translated cyclers, and the sides of\n'
                '`decidability/data/4x2-everywhere-tail-pass.tsv`, decided by the extent family with\n'
                'the tail language as its classes (`decidability/targets/4x2-everywhere.md`).\n'
                'The modules under `Generated/M4N2Everywhere/` and `Generated/M4N2EverywhereTail/` are\n'
                'not in the repository; write them with\n'
                '`python3 decidability/docket4x2/evsweep.py --emit decidability/data/4x2-everywhere-certs.txt '
                'decidability/data/4x2-everywhere-proved.tsv lean decidability/data/4x2-everywhere-tail-pass.tsv`.\n-/\n')
    print('%d modules; root %s' % (len(mods), os.path.join(root, 'EverywhereBatch.lean')))


def main():
    a = sys.argv[1:]
    if a and a[0] == '--emit':
        emit(a[1], a[2], a[3], a[4] if len(a) > 4 else None)
        return
    if len(a) < 2:
        sys.exit(__doc__)
    machines = [l.split()[0] for l in open(a[0]) if l.strip() and not l.startswith('#')]
    out = a[1]
    jobs, tlimit, sets = 8, 60, []
    i = 2
    while i < len(a):
        if a[i] == '--jobs':
            jobs = int(a[i + 1]); i += 2
        elif a[i] == '--tlimit':
            tlimit = int(a[i + 1]); i += 2
        elif a[i] == '--set':
            sets.append(a[i + 1]); i += 2
        else:
            sys.exit('unknown ' + a[i])
    sets = sets or ['near']
    os.makedirs(os.path.join(out, 'certs'), exist_ok=True)
    ok = done(os.path.join(out, 'log.tsv'))
    todo = [m for m in machines if m not in ok]
    with ThreadPoolExecutor(jobs) as ex:
        for lines in ex.map(lambda m: one(m, sets, out, tlimit), todo):
            print(lines[-1], flush=True)


if __name__ == '__main__':
    main()
