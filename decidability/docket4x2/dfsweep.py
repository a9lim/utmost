#!/usr/bin/env python3
"""dfsweep.py LIST OUTDIR TAG PROCS LIMIT SET...: ranks over a list of machines with several
refinement patterns at once (4x2-defects.md sections 5 and 6).
dfsweep.py --emit CERTS PROVED ROOT: split modules of every certificate under
ROOT/Generated/M4N2Defect, the theorems listed in PROVED, and ROOT/DefectBatch.lean importing
them (Lake target `DefectBatch`).

A SET is refinement patterns joined by ' + ' (each becomes one `--refine`), with a leading
'sweep:' for `utmost rank --sweep`; '-' is no refinement. Per machine the sets are tried in turn,
LIMIT seconds each, stopping at the first rank, which is appended to OUTDIR/certs-TAG.txt (the
format `utmost rank 4 2 --certs` reads and re-checks); one line a machine goes to
OUTDIR/log-TAG.tsv (machine, OK/NO, set, seconds, transitions left at the last try).
`bsweep.py` is the one-pattern version; the base-phase patterns this adds are
'A:(.*0)?1(...)*[0]' (the left half's ones since its last 0, mod 3) and 'A:[0](...)*1' (the
right half's length to its last 1, mod 3), and the frame patterns that found the counters'
ranks, 'A:.*011(111)*01*[0].*' (the left half's last two zeros are a multiple of 3 apart) and
its mirror 'A:.*[0]1*011(111)*0.*'.
"""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

U = os.environ.get('UTMOST', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..',
                                          'target', 'release', 'utmost'))


def one(spec, outdir, tag, limit, sets):
    t0, last = time.time(), '?'
    for s in sets:
        args = ['nice', '-n', '12', U, 'rank', spec, '--time-limit', str(limit), '--threads', '1',
                '--certs-out', os.path.join(outdir, 'certs-%s.txt' % tag)]
        body = s
        if body.startswith('sweep:'):
            args.append('--sweep')
            body = body[len('sweep:'):]
        if body != '-':
            for p in body.split(' + '):
                args += ['--refine', p]
        try:
            r = subprocess.run(args, capture_output=True, text=True, timeout=limit * 4 + 60)
            text = r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            text = 'timeout'
        if 'rank found and checked' in text:
            return '%s\tOK\t%s\t%.1f\t0' % (spec, s, time.time() - t0)
        m = re.search(r'(\d+) class transitions are left', text)
        last = m.group(1) if m else '?'
    return '%s\tNO\t-\t%.1f\t%s' % (spec, time.time() - t0, last)


def emit(certs, proved, root):
    subprocess.run([U, 'rank', '4', '2', '--certs', certs, '--no-search', '--split-out', proved,
                    '--lean', 'Generated.M4N2Defect', '--lean-root', root], check=True,
                   stdout=subprocess.DEVNULL)
    mods = [l.split('\t')[3].strip() for l in open(proved) if l.strip() and not l.startswith('#')]
    with open(os.path.join(root, 'DefectBatch.lean'), 'w') as f:
        for m in mods:
            f.write('import %s\n' % m)
        f.write('\n/-!\nRoot of the Lake target `DefectBatch`: the holes of\n'
                '`decidability/data/4x2-defect-certs.txt`, each decided by a closed set and a rank\n'
                '(`Utmost/Rank.lean`), checked in pieces. The side automata were refined by patterns\n'
                'that know the phase mod 3 of the last zeros on each side (`utmost rank --refine`,\n'
                '`decidability/targets/4x2-defects.md` section 6), and the ranks found as sweep ranks\n'
                '(`--sweep`), which the frontier level makes ordinary ranks; `Rank.check` takes them\n'
                'as it takes any. The modules under `Generated/M4N2Defect/` are not in the repository;\n'
                'write them with `python3 decidability/docket4x2/dfsweep.py --emit '
                'decidability/data/4x2-defect-certs.txt decidability/data/4x2-defect-proved.tsv lean`.\n-/\n')
    print('%d modules; root %s' % (len(mods), os.path.join(root, 'DefectBatch.lean')))


def main():
    if sys.argv[1] == '--emit':
        emit(sys.argv[2], sys.argv[3], sys.argv[4])
        return
    lst, outdir, tag, procs, limit = sys.argv[1:6]
    sets = sys.argv[6:]
    os.makedirs(outdir, exist_ok=True)
    ms = [l.split()[0] for l in open(lst) if l.strip() and not l.startswith('#')]
    log = os.path.join(outdir, 'log-%s.tsv' % tag)
    with ThreadPoolExecutor(int(procs)) as ex:
        for line in ex.map(lambda m: one(m, outdir, tag, int(limit), sets), ms):
            with open(log, 'a') as f:
                f.write(line + '\n')
            print(line, flush=True)
    with open(log, 'a') as f:
        f.write('DONE\n')


if __name__ == '__main__':
    main()
