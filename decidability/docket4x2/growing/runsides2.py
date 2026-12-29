#!/usr/bin/env python3
"""runsides.py's run-parse sides times a counter of 1-runs mod p (4x2-growing.md).

    runsides2.py [--L SPEC] [--R SPEC] [--cL P] [--cR P] [--closed FILE] [--time S]
                 [--exempt PAT ...] [--sides-out FILE] [--lean] -- MACHINE

Each side automaton is runsides.py's (the run in progress: its symbol and its length exact up
to K, then mod P) times the number of 1-runs read so far, mod cL (left) or cR (right); a
counter of 1 is no counter. Reads its half-tape from the far end, as runsides.py's do.
"""
import argparse, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
from runsides import auto, U


def counted(spec, p):
    k, d = auto(spec)
    # run-automaton state 0 is the blank far end; a 1-run starts when the next state is a
    # 1-run state entered from a non-1 state. Recover which states are 1-run states: the
    # state after reading 1 from state 0 is the first 1-run state; all states reachable by
    # reading 1 are 1-run states.
    one = set(d[s * 2 + 1] for s in range(k))
    st = [(s, c) for s in range(k) for c in range(p)]
    idx = {x: i for i, x in enumerate(st)}
    dd = []
    for (s, c) in st:
        for y in (0, 1):
            t = d[s * 2 + y]
            nc = (c + 1) % p if (y == 1 and s not in one) else c
            dd.append(idx[(t, nc)])
    # state (0, 0) must be index 0 and blank-stable: reading 0 from (0,0) gives (0,0)
    return len(st), dd


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('machine')
    ap.add_argument('--L', default='0=3.2,1=0.1')
    ap.add_argument('--R', default='0=1.1,1=3.2')
    ap.add_argument('--cL', type=int, default=1)
    ap.add_argument('--cR', type=int, default=1)
    ap.add_argument('--closed')
    ap.add_argument('--time', default='60')
    ap.add_argument('--exempt', action='append', default=[])
    ap.add_argument('--sides-out')
    ap.add_argument('--lean', action='store_true')
    a = ap.parse_args()
    kl, dl = counted(a.L, a.cL)
    kr, dr = counted(a.R, a.cR)
    line = '%d\t%d\t%s\t%s' % (kl, kr, ','.join(map(str, dl)), ','.join(map(str, dr)))
    with tempfile.TemporaryDirectory() as tmp:
        sides = a.sides_out or os.path.join(tmp, 'sides.txt')
        open(sides, 'w').write(line + '\n')
        closed = a.closed
        if closed is None:
            closed = os.path.join(tmp, 'closed.txt')
            ev = subprocess.run([sys.executable, os.path.join(HERE, '..', 'evtc.py'), a.machine],
                                capture_output=True, text=True, check=True)
            open(closed, 'w').write(ev.stdout)
        args = [U, 'rank', a.machine, '--sweep', '--threads', '1', '--time-limit', a.time,
                '--closed', '@' + closed]
        for e in a.exempt:
            args += ['--exempt', e]
        if a.lean:
            args += ['--lean', 'machine']
        r = subprocess.run(args, env=dict(os.environ, UTMOST_RANK_SIDES=sides),
                           capture_output=True, text=True)
    if a.lean:
        if r.returncode != 0:
            sys.exit('no rank')
        sys.stdout.write(r.stdout)
        return
    if r.returncode != 0 and not r.stdout.strip():
        sys.exit('utmost failed: ' + (r.stderr.strip().split('\n') or [''])[-1][:300])
    print('RANK' if r.returncode == 0 else 'NO RANK', (r.stdout.strip().split('\n') or [''])[-1][:200])


if __name__ == '__main__':
    main()
