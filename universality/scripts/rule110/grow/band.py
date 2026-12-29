"""Pairs in a far band followed by standard pairs: clean model with tags,
exact check, and per pair the remnant + char event, the data that cross
the last char, and the opener of the next pair.

python3 band.py c1 n0 n1 [K]
"""
import sys
import glib
import slib


def one(c1, n, K=40, g=606, exact=True):
    ns = [n, 25, 5, 25, 7, 25, 9] if c1 == 38 else [n, 25, 8, 25, 10, 25, 12]
    Ls = [273 + 42 * m for m in ns]
    items = glib.tape_items(g, c1, K, Ls)
    evs, objs, ok = glib.replay(items, K)
    same = None
    if exact and ok:
        t0 = max(v[0] for nm, v in items)
        tend = max(e[0] for e in evs) + 1500 if evs else 3000
        f, out = glib.run(items, tend - t0, t0)
        pred = [(nm, v) for nm, v, tg in objs]
        same = bool(slib.matches(f, pred))
    first = next(('%s+%s->%s' % (g1, g2, '.'.join(nm for nm, v, tg in new))
                  for tm, t1, g1, t2, g2, cls, new in evs if t2 == 'c2'), None)
    data3, opener = [], None
    for tm, t1, g1, t2, g2, cls, new in evs:
        if t2 == 'c3' and g1 == 'A' and g2 == 'Ebar':
            if cls in (10, 24, 66, 80):
                data3.append('%s@%d' % (t1, cls))
            else:
                opener = (t1, cls)
                break
    return first, data3, opener, ok, same


if __name__ == '__main__':
    c1, n0, n1 = map(int, sys.argv[1:4])
    K = int(sys.argv[4]) if len(sys.argv) > 4 else 40
    for n in range(n0, n1 + 1):
        first, data3, opener, ok, same = one(c1, n, K)
        good = same and opener is not None and opener[1] == c1
        print('c1=%d n=%3d %-28s data %-22s opener %-12s clean %s exact %s%s' % (
            c1, n, first, ','.join(data3), opener, ok, same,
            '  GOOD %d' % len(data3) if good else ''), flush=True)
