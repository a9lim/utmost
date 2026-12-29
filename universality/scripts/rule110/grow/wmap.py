"""The write map, exact CA: a tape of pairs read by the g = 606 read point,
uniform F blanks; the separations of the written chars as n values, after
the crossing that each written char takes before its right neighbour is
written (an X crossing moves a char by +78 in L).  Every written char is
crossed by the datum that writes the next one, so the separation of
written chars i, i+1 in the tape is L(w_{i+1} - w_i) - 78.

python3 wmap.py n1,m1,n2,... [cB gap K]
"""
import sys
import glib
import slib


def written_seps(ns, cB=38, gap=57, K=None, g=606, c1=38, exact=True, s=0):
    Ls = [273 + 42 * n for n in ns]
    K = K or 9 * (len(ns) + 1) // 2 + 4
    items, t0 = glib.cycle_items(g, c1, K, Ls, cB=cB, nB=len(ns) + 6, gap_cells=gap, s=s)
    evs, objs, ok = glib.replay(items, K)
    w = glib.written(evs)
    seps = []
    for a, b in zip(w, w[1:]):
        L, d = glib.sep(a[1], b[1])
        seps.append((a[2], b[2], glib.nval(L - 78), (d + 24) % 84))
    same = None
    if exact:
        tend = max(e[0] for e in evs) + 1500
        f, out = glib.run(items, tend - t0, t0)
        pred = [(nm, v) for nm, v, tg in objs]
        same = bool(ok and slib.matches(f, pred))
    return w, seps, ok, same


if __name__ == '__main__':
    ns = [int(z) for z in sys.argv[1].split(',')]
    cB = int(sys.argv[2]) if len(sys.argv) > 2 else 38
    gap = int(sys.argv[3]) if len(sys.argv) > 3 else 57
    K = int(sys.argv[4]) if len(sys.argv) > 4 and sys.argv[4] != '-' else None
    s = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    w, seps, ok, same = written_seps(ns, cB, gap, K, s=s)
    print('written by:', ' '.join('%s@%s' % (x[2], x[3]) for x in w), ' clean', ok, 'exact', same)
    for s in seps:
        print('   %-6s %-6s n=%s d=%d' % s)
