"""vsweep.py LIST OUTDIR TAG PROCS LIMIT: `utmost rank SPEC` (one thread, LIMIT seconds) for each line
`machine variant` of LIST and each mode of MODES (default none,right,left,both: no exemption, the right
frontier `ABCD:.*[0]` exempt, the left `ABCD:[0].*`, both). The variant is `learnt` or the name of a
side-automaton file (`../bdom.py sides VARIANT` output) in SIDESDIR (default ./sides), given through
UTMOST_RANK_SIDES. CLOSEDDIR: a directory of `<machine>.txt` pattern files given as `--closed`;
PLAIN=1: no `--sweep`; EXTRA: more flags. Log OUTDIR/log-TAG.tsv: machine, variant, mode, OK/NO,
seconds, transitions left, side states; each run's output in OUTDIR/TAG-<machine>-<variant>-<mode>.log.
4x2-noclosed.md."""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
HERE = os.path.dirname(os.path.abspath(__file__))
U = os.environ.get('UTMOST', os.path.join(HERE, '..', '..', '..', 'target', 'release', 'utmost'))
MODES = {'none': [], 'right': ['ABCD:.*[0]'], 'left': ['ABCD:[0].*'], 'both': ['ABCD:.*[0]', 'ABCD:[0].*']}
WANT = os.environ.get('MODES', 'none,right,left,both').split(',')
def one(m, v, mode, outdir, tag, limit):
    t0 = time.time()
    args = ['nice', '-n', '12', U, 'rank', m, '--time-limit', str(limit), '--threads', '1'] + ([] if os.environ.get('PLAIN') else ['--sweep']) + [
            '--certs-out', os.path.join(outdir, 'certs-%s-%s.txt' % (tag, mode))]
    env = dict(os.environ)
    if v != 'learnt':
        env['UTMOST_RANK_SIDES'] = os.path.join(os.environ.get('SIDESDIR', 'sides'), v + '.txt')
    if os.environ.get('CLOSEDDIR'):
        for p in open(os.path.join(os.environ['CLOSEDDIR'], m + '.txt')):
            p = p.strip()
            if p and not p.startswith('#'): args += ['--closed', p]
    for p in MODES[mode]: args += ['--exempt', p]
    args += os.environ.get('EXTRA', '').split()
    try:
        r = subprocess.run(args, capture_output=True, text=True, timeout=limit * 4 + 120, env=env)
        text = r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        text = 'timeout'
    open(os.path.join(outdir, '%s-%s-%s-%s.log' % (tag, m, v, mode)), 'w').write(text)
    ok = 'rank found and checked' in text
    mm = re.findall(r'(\d+) class transitions are left', text)
    ss = re.findall(r'side_states=(\d+x\d+)', text)
    left = '0' if ok else (mm[-1] if mm else ('err' if 'error' in text else '?'))
    return '%s\t%s\t%s\t%s\t%.1f\t%s\t%s' % (m, v, mode, 'OK' if ok else 'NO', time.time() - t0, left, ','.join(ss))
lst, outdir, tag, procs, limit = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
jobs = [l.split()[:2] for l in open(lst) if l.strip() and not l.startswith('#')]
os.makedirs(outdir, exist_ok=True)
with ThreadPoolExecutor(procs) as ex, open(os.path.join(outdir, 'log-%s.tsv' % tag), 'a') as f:
    futs = [ex.submit(one, m, v, mode, outdir, tag, limit) for m, v in jobs for mode in WANT]
    for fu in as_completed(futs):
        f.write(fu.result() + '\n'); f.flush()
    f.write('DONE\n')
