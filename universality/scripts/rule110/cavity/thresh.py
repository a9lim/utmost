"""An escort in the cavity with the meeting point walked across it: gun 1,
an Ebar at gap e behind it (it locks into gun 1's frame), gun 2 started n
periods early (its B train in the cavity) about D right of gun 1.  As n
grows the meeting point moves left past the escort.  Reports, after T
steps: each gun's state (place and phase relative to its unperturbed world
line, or dead), the gun-frame period of the window between them, and the
objects in the cavity.

python3 -I thresh.py D e T n [n ...]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cav
from prefill import window_period


def build(D, e, n, T, X='Ebar', j=0):
    left = int(18.5 * n) + 60
    nm, co = cav.gun_window(n, left, 150) if n else ('gun', 28)
    items = [('g', 'gun', 0, 0), ('g', X, j, e)]
    row0, _ = cav.build(items, T)
    # place gun 2's window so its core is about D right of gun 1's core
    g1 = cav.gun_cores(row0, 1)[0]
    used = len(row0.rstrip('01')) if False else None
    row, lead = cav.build(items + [('g', nm, 0, 0)], T)
    g1 = cav.gun_cores(row, 1)[0]
    g2 = cav.gun_cores(row, 2)[1]
    extra = D - (g2 - g1)
    if extra > 0:
        row, lead = cav.build(items + [('g', nm, 0, extra)], T)
        g1, g2 = cav.gun_cores(row, 2)
    return row, g1, g2


def gun_state(run, g0, n=77):
    """(dt, dx) of the gun nearest its unperturbed world line within the
    next period, or None (dead); advances the run n steps."""
    found = None
    for i in range(n):
        s, off = run.string()
        t = run.t
        exp = g0 - 20 * t / 77 + off
        hits = cav.find_gun(s, int(exp) - 300, int(exp) + 300)
        if hits and found is None:
            k, r = divmod(t, 77)
            x = min(hits, key=lambda h: abs(h - exp)) - off
            found = (r, x - (g0 - 20 * k))
        run.go(1)
    return found


def main():
    D, e, T = map(int, sys.argv[1:4])
    for n in map(int, sys.argv[4:]):
        row, g1, g2 = build(D, e, n, T + 77 * 20)
        r = cav.Run(row)
        r.go(T)
        p1 = round(g1 - 20 * r.t / 77)
        objs = r.objects(p1 + 40, p1 + (g2 - g1) - 40)
        desc = ' '.join('%s@%d' % (nm.split('#')[0], ab[0] - p1) for nm, v, ab in objs if nm != 'A')
        nA = sum(1 for nm, v, ab in objs if nm == 'A')
        s1 = gun_state(r, g1)
        s2 = gun_state(r, g2)
        per = window_period(r, g1, g2, K=16, left=60, right=60)
        print('n %3d sep %d gun1 %s gun2 %s period %s | %dA %s' % (n, g2 - g1, s1, s2, per, nA, desc), flush=True)


if __name__ == '__main__':
    main()
