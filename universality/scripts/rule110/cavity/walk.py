"""Walk the meeting zone of a two-gun cavity toward gun 1 by starting gun 2
n periods early (its B train already in the cavity), at fixed gun separation
about D.  Reports the meeting zone, the gun-frame period of the whole
window, and the external streams' gap words (widths of the defects left of
gun 1, A gap classes right of gun 2).

python3 -I walk.py D T n [n ...]
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cav
from prefill import window_period


def build(D, n, T):
    left = int(18.5 * n) + 60
    nm, co = cav.gun_window(n, left, 150) if n else ('gun', 28)
    # gap so that the gun-2 core lands about D right of gun 1's core
    gap = max(0, D - 41 - 28 - co - 28)
    row, lead = cav.build([('g', 'gun', 0, 0), ('g', nm, 0, gap)], T)
    g1, g2 = cav.gun_cores(row, 2)
    return row, g1, g2


def ext_streams(run, g1, g2, span=1500):
    p1 = int(round(g1 - 20 * run.t / 77))
    p2 = int(round(g2 - 20 * run.t / 77))
    objs = run.objects(p2 + 100, p2 + span)
    names = [nm.split('#')[0] for nm, v, ab in objs]
    from srclib import a_gaps
    ks = a_gaps(objs)
    Ld = run.defects(p1 - span, p1 - 80)
    return [w for a, b, w in Ld], ks, names


def main():
    D, T = int(sys.argv[1]), int(sys.argv[2])
    for n in map(int, sys.argv[3:]):
        row, g1, g2 = build(D, n, T + 77 * 14)
        r = cav.Run(row)
        r.go(T)
        m = cav.meet(r, g1, g2)
        Lw, ks, names = ext_streams(r, g1, g2)
        per = window_period(r, g1, g2)
        print('n %3d sep %d meet %s period %d | left widths %s | right k %s' % (
            n, g2 - g1, m, per, ''.join('%x' % w for w in Lw[-30:]),
            ''.join('-' if k is None else str(k) for k in ks)), flush=True)


if __name__ == '__main__':
    main()
