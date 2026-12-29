"""Coarse exact trace of a read point: every `dt` steps, the objects
(identify) with positions, so DIFF cases can be read by eye.

python3 trace.py g c1 K n1,m1,... T dt [cB gap nB]
"""
import sys
import glib
import readpt
import slib


if __name__ == '__main__':
    g, c1, K = map(int, sys.argv[1:4])
    ns = [int(z) for z in sys.argv[4].split(',')]
    T, dt = int(sys.argv[5]), int(sys.argv[6])
    Ls = [273 + 42 * n for n in ns]
    if len(sys.argv) > 7:
        cB, gap, nB = map(int, sys.argv[7:10])
        items, t0 = glib.cycle_items(g, c1, K, Ls, cB=cB, nB=nB, gap_cells=gap)
    else:
        items = readpt.tape_items(g, c1, K, Ls)
        t0 = max(v[0] for n, v in items)
    f = slib.Field(items, t0, margin=2 * T + 800, minsep=1)
    done = 0
    while done < T:
        f.run(dt)
        done += dt
        out = f.identify()
        # skip leaders far left: show only objects right of the first non-A
        k = 0
        while k < len(out) and out[k][0] == 'A':
            k += 1
        nA = k
        row = ' '.join('%s@%d' % (n, ab[0]) for n, v, ab in out[k:])
        print('t=%6d  [%d A left]  %s' % (done, nA, row))
