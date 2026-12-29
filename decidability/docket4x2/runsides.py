#!/usr/bin/env python3
"""A rank over side automata that parse runs (`4x2-easy.md` §4-5).

    runsides.py [--L SPEC] [--R SPEC] [--closed FILE] [--time S] [--exempt PAT ...]
                [--sides-out FILE] [--lean] -- MACHINE

Each side automaton reads its half-tape from the far end and tracks the run in progress: its
symbol, and its length exact up to K and then mod P. A SPEC gives K.P per symbol, as in
`0=3.2,1=0.1` (0-runs 1, 2, 3, then even/odd; 1-runs one class). The defaults are #6's:
left 0-runs by length and right 1-runs by length, the other symbol as one run or longer.
The automata go to `utmost rank --sweep` through `UTMOST_RANK_SIDES`, with evtc's closed set
unless `--closed` names one. Prints the sides line (the format `UTMOST_RANK_SIDES` reads) and
whether a rank was found; `--lean` prints the emitted Lean on stdout instead.
"""
import argparse, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
U = os.path.join(HERE, '..', '..', 'target', 'release', 'utmost')


def auto(spec):
    """(states, transitions d[a*2+x]) for one side; state 0 is the blank far end."""
    KP = {}
    for part in spec.split(','):
        sym, kp = part.split('=')
        k, p = kp.split('.')
        KP[int(sym)] = (int(k), int(p))
    def classes(s):
        K, P = KP[s]
        return list(range(1, K + 1)) + [('t', i) for i in range(P)]
    st = [None] + [(s, c) for s in (0, 1) for c in classes(s)]
    idx = {x: i for i, x in enumerate(st)}
    def nxt(s, c):
        K, P = KP[s]
        if isinstance(c, int):
            return c + 1 if c < K else ('t', 0)
        return ('t', (c[1] + 1) % P)
    first = lambda s: 1 if KP[s][0] >= 1 else ('t', 0)
    d = []
    for x in st:
        for y in (0, 1):
            if x is None:
                d.append(0 if y == 0 else idx[(1, first(1))])
            else:
                s, c = x
                d.append(idx[(s, nxt(s, c))] if y == s else idx[(y, first(y))])
    return len(st), d


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('machine')
    ap.add_argument('--L', default='0=3.2,1=0.1')
    ap.add_argument('--R', default='0=1.1,1=3.2')
    ap.add_argument('--closed')
    ap.add_argument('--time', default='300')
    ap.add_argument('--exempt', action='append', default=[])
    ap.add_argument('--sides-out')
    ap.add_argument('--lean', action='store_true')
    a = ap.parse_args()
    kl, dl = auto(a.L)
    kr, dr = auto(a.R)
    line = '%d\t%d\t%s\t%s' % (kl, kr, ','.join(map(str, dl)), ','.join(map(str, dr)))
    with tempfile.TemporaryDirectory() as tmp:
        sides = a.sides_out or os.path.join(tmp, 'sides.txt')
        open(sides, 'w').write(line + '\n')
        closed = a.closed
        if closed is None:
            closed = os.path.join(tmp, 'closed.txt')
            ev = subprocess.run([sys.executable, os.path.join(HERE, 'evtc.py'), a.machine],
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
    print('sides', line.replace('\t', ' '))
    if r.returncode != 0 and not r.stdout.strip():
        # An empty stdout means the binary refused the arguments (for example a
        # build from before `--closed @FILE`), not that the search failed;
        # `cargo build --release` in this checkout fixes that.
        sys.exit('utmost failed: ' + (r.stderr.strip().split('\n') or [''])[-1][:300])
    print('RANK' if r.returncode == 0 else 'NO RANK', (r.stdout.strip().split('\n') or [''])[-1][:200])


if __name__ == '__main__':
    main()
