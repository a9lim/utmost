"""One whole read-and-write cycle, exact CA: leaders at gap g opening the
tape at class c1, a tape of within/between separations n (L = 273 + 42 n),
uniform F blanks at class cB, gap `gap` cells.  Prints what is left: the
unread chars, the written chars and their separations (as n where on the
d = 21 grid), the blanks left, and anything else.

python3 cyc.py g c1 K n1,m1,n2,... cB gap T [nB]
"""
import sys
import glib
import slib


def show(out):
    rows = []
    for n, v, ab in out:
        rows.append('%s@%d' % (n, ab[0]))
    return ' '.join(rows)


if __name__ == '__main__':
    g, c1, K = map(int, sys.argv[1:4])
    ns = [int(z) for z in sys.argv[4].split(',')]
    cB, gap, T = map(int, sys.argv[5:8])
    nB = int(sys.argv[8]) if len(sys.argv) > 8 else 12
    Ls = [273 + 42 * n for n in ns]
    items, t0 = glib.cycle_items(g, c1, K, Ls, cB=cB, nB=nB, gap_cells=gap)
    f, out = glib.run(items, T, t0)
    # objects right of the read point: drop A's (data) and left movers
    keep = [(n, v, ab) for n, v, ab in out]
    print('objects:', show(keep))
    s = glib.seps(keep)
    chain = []
    for (n, v, ab), sp in zip(keep, s + [None]):
        chain.append(n)
        if sp is not None:
            L, d = sp
            chain.append('[n=%s d=%d]' % (glib.nval(L), d))
    print(' '.join(chain))
