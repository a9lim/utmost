"""Downstream of locked escorts, the gun's A's have crossed them; does a
C placed there now absorb the stream (a gun-powered plug, falling behind
the gun)?  Payload as in gunarr.py.  Prints, every `every` steps, the
non-A defects right of gun + 120 in gun-frame coordinates, and the number
of A's right of the rightmost non-A defect (A's still headed to the wall).

python3 -I plugprobe.py T every j:gap[:name] ...
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gunarr


def run(payload, T, every, quiet=False):
    row, lead = gunarr.build(payload, T)
    W = len(row)
    x = int(row, 2)
    hist = []
    for t in range(T + 1):
        if t % every == 0:
            g = gunarr.gun_pos(t)
            g0 = round(g)
            ds = gunarr.snapshot(x, W, lead, g0 + 80, W - lead - 40)
            non = [(a - g0, w) for a, w in ds if w != 6]
            lastnon = max([a for a, w in non], default=-10**9)
            nA = sum(1 for a, w in ds if w == 6 and a - g0 > lastnon)
            hist.append((t, non, nA))
            if not quiet:
                print(t, '| A>%d' % nA, '|', ' '.join('%d:w%d' % p for p in non), flush=True)
        x = gunarr.step(x)
    return hist


if __name__ == '__main__':
    T, every = int(sys.argv[1]), int(sys.argv[2])
    payload = []
    for a in sys.argv[3:]:
        p = a.split(':')
        payload.append((int(p[0]), int(p[1]), p[2]) if len(p) == 3 else (int(p[0]), int(p[1])))
    run(payload, T, every)
