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
`--certs` file.

The sets (4x2-everywhere.md, section 2): an alternating stretch `(10)^k` is
walled by two equal neighbours, so the side automata that know the nearest cell
of the half-tape beyond the cell they read (`near`) are often enough; `near2`
knows the two nearest cells; `nearL`/`nearR` one side only; `mark11` adds
whether a `11` has been seen.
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
}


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


def main():
    a = sys.argv[1:]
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
