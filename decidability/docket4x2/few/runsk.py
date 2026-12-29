#!/usr/bin/env python3
"""runsk.py: side automata that remember the last k runs, for `utmost rank --sweep`.

    runsk.py [--L SPEC] [--R SPEC] [--kL K] [--kR K] [--closed FILE] [--time S]
             [--exempt PAT ...] [--lean] -- MACHINE

Like `../runsides.py` (on main), which tracks only the run in progress, but each side automaton
keeps the classes of the last k runs read (from the far end, so the k runs nearest the head).
A SPEC gives K.P per symbol as there: lengths exact up to K, then mod P. k = 1 is runsides.
Few lane, `../../targets/4x2-few.md`.
"""
import argparse, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
U = os.path.join(HERE, '..', '..', '..', 'target', 'release', 'utmost')


def auto(spec, k):
    KP = {}
    for part in spec.split(','):
        sym, kp = part.split('=')
        a, b = kp.split('.')
        KP[int(sym)] = (int(a), int(b))
    def first(s):
        return 1 if KP[s][0] >= 1 else ('t', 0)
    def nxt(s, c):
        K, P = KP[s]
        if isinstance(c, int):
            return c + 1 if c < K else ('t', 0)
        return ('t', (c[1] + 1) % P)
    def go(st, y):
        if st == ():
            return () if y == 0 else ((1, first(1)),)
        s, c = st[-1]
        if y == s:
            return st[:-1] + ((s, nxt(s, c)),)
        return (st + ((y, first(y)),))[-k:]
    states, idx, todo = [()], {(): 0}, [()]
    d = {}
    while todo:
        st = todo.pop()
        for y in (0, 1):
            t = go(st, y)
            if t not in idx:
                idx[t] = len(states); states.append(t); todo.append(t)
            d[(idx[st], y)] = idx[t]
    return len(states), [d[(i, y)] for i in range(len(states)) for y in (0, 1)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('machine')
    ap.add_argument('--L', default='0=3.2,1=1.1')
    ap.add_argument('--R', default='0=3.2,1=1.1')
    ap.add_argument('--kL', type=int, default=2)
    ap.add_argument('--kR', type=int, default=2)
    ap.add_argument('--closed')
    ap.add_argument('--time', default='60')
    ap.add_argument('--exempt', action='append', default=[])
    ap.add_argument('--lean', action='store_true')
    a = ap.parse_args()
    kl, dl = auto(a.L, a.kL)
    kr, dr = auto(a.R, a.kR)
    line = '%d\t%d\t%s\t%s' % (kl, kr, ','.join(map(str, dl)), ','.join(map(str, dr)))
    with tempfile.TemporaryDirectory() as tmp:
        sides = os.path.join(tmp, 'sides.txt')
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
    print('sides', kl, kr)
    print('RANK' if r.returncode == 0 else 'NO RANK', (r.stdout.strip().split('\n') or [''])[-1][:200])


if __name__ == '__main__':
    main()
