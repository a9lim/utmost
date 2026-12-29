"""tcsweep.py LIST OUTDIR TAG PROCS LIMIT: rank over a given closed set (CLOSEDDIR/<m>.txt) with refinements.
Each try: (refine set, sweep flag). Stops at first rank. Logs machine, OK/NO, try, secs, left."""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
U = os.environ.get('UTMOST', 'target/release/utmost')
CLOSED = os.environ.get('CLOSEDDIR', 'evtc')
SETS = {
    'none': [],
    'near': ['A:.*1[0]1.*'],
    'near2': ['A:.*1[0]1.*', 'A:.*1.[0].1.*'],
    'near3': ['A:.*1[0]1.*', 'A:.*1.[0].1.*', 'A:.*1..[0]..1.*'],
    'mark11': ['A:.*1[0]1.*', 'A:.*11.*[0]', 'A:[0].*11.*'],
    'mark00': ['A:.*1[0]1.*', 'A:.*00.*[0]', 'A:[0].*00.*'],
}
TRIES = [t.split(':') for t in os.environ.get('TRIES', 'none:p,none:s,near:p,near:s').split(',')]

def one(m, outdir, tag, limit):
    t0 = time.time(); last = '?'
    closed = [l.strip() for l in open(os.path.join(CLOSED, m + '.txt')) if l.strip() and not l.startswith('#')]
    for i, (s, f) in enumerate(TRIES):
        args = ['nice', '-n', '12', U, 'rank', m, '--time-limit', str(limit), '--threads', '1',
                '--certs-out', os.path.join(outdir, 'certs-%s.txt' % tag)]
        for p in closed: args += ['--closed', p]
        for p in SETS[s]: args += ['--refine', p]
        if f == 's': args.append('--sweep')
        args += os.environ.get('EXTRA', '').split()
        try:
            r = subprocess.run(args, capture_output=True, text=True, timeout=limit * 4 + 60)
            text = r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            text = 'timeout'
        if 'rank found and checked' in text:
            return '%s\tOK\t%s:%s\t%d\t%.1f\t0' % (m, s, f, i, time.time() - t0)
        mm = re.search(r'(\d+) class transitions are left', text)
        last = mm.group(1) if mm else ('noclosed' if 'error' in text and 'class transitions' not in text else '?')
    return '%s\tNO\t-\t%d\t%.1f\t%s' % (m, len(TRIES), time.time() - t0, last)

lst, outdir, tag, procs, limit = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
ms = [l.split()[0] for l in open(lst) if l.strip() and not l.startswith('#')]
os.makedirs(outdir, exist_ok=True)
with ThreadPoolExecutor(procs) as ex, open(os.path.join(outdir, 'log-%s.tsv' % tag), 'a') as f:
    futs = [ex.submit(one, m, outdir, tag, limit) for m in ms]
    for fu in as_completed(futs):
        f.write(fu.result() + '\n'); f.flush()
    f.write('DONE\n')
