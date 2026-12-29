#!/usr/bin/env python3
"""bsweep.py LIST OUTDIR TAG [PROCS] [LIMIT] [REFINE...]: sweep ranks over a list of machines
(4x2-bouncers.md sections 2-4).
bsweep.py --emit CERTS PROVED ROOT: split modules of every certificate under
ROOT/Generated/M4N2Sweep, the theorems listed in PROVED, and ROOT/SweepBatch.lean importing them
(Lake target `SweepBatch`).

For each machine of LIST, `utmost rank SPEC --sweep` (only turns and steps onto the frontier
have to fall; `rank::frontier_level` then makes the result an ordinary rank, checked by
`rank::check`), once per refinement pattern in turn ('-' for none), LIMIT seconds each,
stopping at the first rank. With BSWEEP=plain in the environment the tries are ordinary
searches (no --sweep); with BSWEEP=both each pattern is tried ordinary first, then as a sweep. A rank is appended to OUTDIR/certs-TAG.txt in the format `--certs`
reads; one line a machine goes to OUTDIR/log-TAG.tsv (machine, OK/NO, pattern, try, seconds,
needed transitions left at the last try; the pattern has ' sweep' after it when the rank is a
sweep rank), which ends with DONE. Runs at nice 12.

Patterns that have paid: '-', 'A:.*1[0]1.*' (side automata that know the nearest cell on each
side), 'A:.*(01|10)[0](01|10).*' (two cells: the odd-weight suffixes separate all four).
"""
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

U = os.environ.get('UTMOST', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..',
                                          'target', 'release', 'utmost'))


def one(spec, outdir, tag, limit, pats):
    t0 = time.time()
    last = ''
    mode = os.environ.get('BSWEEP', 'sweep')
    flags = {'sweep': [['--sweep']], 'plain': [[]], 'both': [[], ['--sweep']]}[mode]
    tries = [(pat, f) for pat in pats for f in flags]
    for i, (pat, flag) in enumerate(tries):
        args = ['nice', '-n', '12', U, 'rank', spec, '--time-limit', str(limit),
                '--certs-out', os.path.join(outdir, 'certs-%s.txt' % tag)] + flag
        if pat != '-':
            args += ['--refine', pat]
        try:
            r = subprocess.run(args, capture_output=True, text=True, timeout=limit * 4 + 60)
            text = r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            text = 'timeout'
        if 'rank found and checked' in text:
            return '%s\tOK\t%s%s\t%d\t%.1f\t0' % (spec, pat, ' sweep' if flag else '', i,
                                                 time.time() - t0)
        m = re.search(r'(\d+) class transitions are left', text)
        last = m.group(1) if m else '?'
    return '%s\tNO\t-\t%d\t%.1f\t%s' % (spec, len(tries), time.time() - t0, last)


def emit(certs, proved, root):
    subprocess.run([U, 'rank', '4', '2', '--certs', certs, '--split-out', proved,
                    '--lean', 'Generated.M4N2Sweep', '--lean-root', root], check=True,
                   stdout=subprocess.DEVNULL)
    mods = [l.split('\t')[3].strip() for l in open(proved) if l.strip() and not l.startswith('#')]
    with open(os.path.join(root, 'SweepBatch.lean'), 'w') as f:
        for m in mods:
            f.write('import %s\n' % m)
        f.write('\n/-!\nRoot of the Lake target `SweepBatch`: the holes of\n'
                '`decidability/data/4x2-sweep-certs.txt`, each decided by a closed set and a rank\n'
                '(`Utmost/Rank.lean`), checked in pieces. The side automata were refined by a window\n'
                'pattern (`utmost rank --refine`), and the ranks found as sweep ranks (`--sweep`: only\n'
                'turns and steps onto the frontier have to fall), which the frontier level\n'
                '(`rank::frontier_level`, `decidability/targets/4x2-bouncers.md` section 3) makes\n'
                'ordinary ranks, or as ordinary ranks; `Rank.check` takes them all alike. The modules\n'
                'under `Generated/M4N2Sweep/` are not in the repository; write them with\n'
                '`python3 decidability/docket4x2/bsweep.py --emit decidability/data/4x2-sweep-certs.txt '
                'decidability/data/4x2-sweep-proved.tsv lean`.\n-/\n')
    print('%d modules; root %s' % (len(mods), os.path.join(root, 'SweepBatch.lean')))


def main():
    if sys.argv[1] == '--emit':
        emit(sys.argv[2], sys.argv[3], sys.argv[4])
        return
    lst, outdir, tag = sys.argv[1], sys.argv[2], sys.argv[3]
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    limit = int(sys.argv[5]) if len(sys.argv) > 5 else 30
    pats = sys.argv[6:] or ['-']
    specs = [l.split()[0] for l in open(lst) if l.strip() and not l.startswith('#')]
    log = os.path.join(outdir, 'log-%s.tsv' % tag)
    with ThreadPoolExecutor(procs) as ex, open(log, 'a') as f:
        futs = [ex.submit(one, s, outdir, tag, limit, pats) for s in specs]
        for fu in as_completed(futs):
            f.write(fu.result() + '\n')
            f.flush()
        f.write('DONE\n')


if __name__ == '__main__':
    main()
