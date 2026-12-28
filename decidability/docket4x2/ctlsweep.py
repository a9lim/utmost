#!/usr/bin/env python3
"""ctlsweep.py SPEC OUTDIR [CONFLICTS]: a closed set from generalized runs
(ctl.build_greedy, if it settles every small start), then utmost rank over it
refined by each pattern of a list in turn (none first), stopping at the first
rank. Prints SPEC, OK/NO, the closed-set source, the pattern, the try number,
seconds."""
import os, sys, subprocess, time, signal
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ctl
HERE = os.path.dirname(os.path.abspath(__file__))
REFINE = os.environ.get('REFINE', os.path.join(HERE, 'refine.py'))

U = os.environ.get('UTMOST', 'utmost')
spec, outdir = sys.argv[1], sys.argv[2]
conf = sys.argv[3] if len(sys.argv) > 3 else '250000'


class Timeout(Exception):
    pass


def alarm(*_):
    raise Timeout()


signal.signal(signal.SIGALRM, alarm)
signal.alarm(150)
try:
    P, why, ch = ctl.build_greedy(spec)
except Timeout:
    P, why = None, 'timeout'
signal.alarm(0)
closed = []
src = 'learnt'
if P and why.startswith('settles'):
    closed = [a for p in P for a in ('--closed', p)]
    src = 'ctl%d' % len(P)

gap = ['A:10*[0]', 'A:[0]0*1', 'A:.*1[0]0*1', 'A:10*[0]0*1', 'A:10*1.*[0]',
       'A:[0].*10*1', 'A:.*11.*[0]', 'A:[0].*11.*']
try:
    top = subprocess.run(['python3', REFINE, '--blocks', spec], capture_output=True, text=True, timeout=120).stdout.split()[:2]
except Exception:
    top = []
top = top or ['10', '1']
k1 = []
for u in top:
    k1 += ['A:[0](%s)*' % u, 'A:(%s)*[0]' % u]
cands = ([None] + gap + k1) if closed else gap
out = os.path.join(outdir, spec + '.txt')
t0 = time.time()
for i, rf in enumerate(cands):
    args = [U, 'rank', spec] + closed + (['--refine', rf] if rf else []) + [
        '--time-limit', '600', '--conflicts', conf, '--certs-out', out]
    try:
        r = subprocess.run(args, capture_output=True, text=True, timeout=700)
        text = r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        text = 'timeout'
    if 'fails its check' in text and closed:
        # the generalized set is not closed after all: fall back to the learnt one
        closed, src = [], 'learnt(ctl not closed)'
        cands_left = gap
        for j, rf2 in enumerate(cands_left):
            args = [U, 'rank', spec, '--refine', rf2, '--time-limit', '600', '--conflicts', conf, '--certs-out', out]
            try:
                r = subprocess.run(args, capture_output=True, text=True, timeout=700)
                text = r.stdout + r.stderr
            except subprocess.TimeoutExpired:
                text = 'timeout'
            if 'rank found and checked' in text:
                print('%s\tOK\t%s\t%s\t%d\t%.1f' % (spec, src, rf2, j, time.time() - t0), flush=True)
                sys.exit(0)
        break
    if 'rank found and checked' in text:
        print('%s\tOK\t%s\t%s\t%d\t%.1f' % (spec, src, rf, i, time.time() - t0), flush=True)
        sys.exit(0)
print('%s\tNO\t%s\t%d tried\t\t%.1f' % (spec, src, len(cands), time.time() - t0), flush=True)
