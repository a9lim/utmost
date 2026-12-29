"""What a glider arriving at a Cook gun from behind (from the right, the
side its A's leave by) does to it: a lone gun is run tau steps, glider X
(phase j) is inserted d cells right of the gun's core end, and after a
settling time the gun is looked for.  Outcomes:
  same       gun at its unperturbed place and phase
  shift dt,dx  gun alive, displaced in spacetime by (dt, dx) mod (77, -20)
  dead       no gun core found in the window over one gun period
The insertion shifts everything right of it (the gun's earlier A's) by a
few cells, which doesn't touch the gun.

python3 -I hitgun.py X taus(lo:hi) ds(lo:hi) [settle]
"""
import os
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cav
from lib import glider_word


def locate(run, g0, n=77):
    """(dt, dx): first time in [run.t, run.t + n) at which the phase-0 core
    appears near the expected place, as a displacement from the
    unperturbed gun's world line reduced to 0 <= dt < 77; None if absent."""
    for i in range(n):
        s, off = run.string()
        t = run.t
        exp = g0 - 20 * t / 77 + off
        hits = cav.find_gun(s, int(exp) - 400, int(exp) + 400)
        if hits:
            x = hits[0] - off
            # unperturbed: core at g0 - 20 k at t = 77 k
            k, r = divmod(t, 77)
            dt = r
            dx = x - (g0 - 20 * k)
            return (dt, dx)
        run.go(1)
    return None


def trial(X, j, tau, d, settle=3000, T0=None, side='R'):
    T = (T0 or settle) + tau + 400
    row, lead = cav.build([('g', 'gun', 0, 0)], T)
    g0 = cav.gun_cores(row, 1)[0]
    r = cav.Run(row)
    r.go(tau)
    s, off = r.string()
    gpos = int(round(g0 - 20 * tau / 77)) + off
    gw = glider_word(X, j)
    p = gpos + 41 + d if side == 'R' else gpos - d - (len(gw) - 28)
    from gliders import phase_of
    if any(phase_of(s[q:q + 14]) is None for q in (p - 14, p, p + 14)):
        return 'skip'
    try:
        new, at, sh = cav.insert(s, p, gw)
    except AssertionError:
        return 'skip'
    r.x = int(new, 2)
    if side == 'L':
        # the insertion point is left of the gun: keep coordinates of the
        # part right of it (the gun) by shifting the left part instead
        r.W = len(new) - off - sh
    else:
        r.W = len(new) - off
    # keep original coordinates left of the insertion: string() pads to W
    r.go(settle)
    loc = locate(r, g0)
    if loc != (0, 0) or not FRONT:
        return loc
    # same place and phase: is the stream ahead of the gun (its B's) the
    # control's?  Compare cells [gun - FRONT, gun - 60) with a control run.
    s2, off2 = r.string()
    gp = int(round(g0 - 20 * r.t / 77))
    rc = cav.Run(row)
    rc.go(r.t)
    s3, off3 = rc.string()
    a = s2[gp - FRONT + off2:gp - 60 + off2]
    b = s3[gp - FRONT + off3:gp - 60 + off3]
    return loc if a == b else 'front'


FRONT = 0


def main():
    X = sys.argv[1]
    side = 'R'
    if X.endswith('@L'):
        X, side = X[:-2], 'L'
    t0, t1 = map(int, sys.argv[2].split(':'))
    d0, d1 = map(int, sys.argv[3].split(':'))
    settle = int(sys.argv[4]) if len(sys.argv) > 4 else 3000
    global FRONT
    FRONT = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    from lib import SPEC
    if X not in SPEC:
        cav.register_st(X)
    per = SPEC[X][0]
    hist = Counter()
    for tau in range(t0, t1):
        for j in range(per):
            for d in range(d0, d1):
                res = trial(X, j, tau, d, settle, side=side)
                if res == 'skip':
                    continue
                key = 'dead' if res is None else res if isinstance(res, str) else ('same' if res == (0, 0) else 'shift %d,%d' % res)
                hist[key] += 1
                print(tau, j, d, key, flush=True)
    print('hist', dict(hist))


if __name__ == '__main__':
    main()
