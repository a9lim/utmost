"""Sweep of pair reads: for each leader gap g = 18 mod 84 (the only class
with no permanent ghost), each opening class c1 in {38, 52}, and each
within-pair separation L (one A-period step, 42, at a time): the route of
pair 1, data that cross char 3 during it, and the leader that opens char
3 (index, class).  'good' = the exact CA agrees with the clean model and
char 3 is opened at class c1 (the read point is back in its start state).

python3 routes.py Lmin Lmax [g,...]  > out_routes.txt
"""
import sys
import slib
import readpt
import multi


def one(g, c1, L, Lfar=1491, K=24):
    Ls = [L, Lfar, Lfar]
    try:
        f, out, items = readpt.run(g, c1, K, Ls, extra=900)
    except ValueError as e:
        return None
    evs, objs, ok = multi.replay(items, K)
    pred = [(nm, v) for nm, v, tg in objs]
    same = bool(ok and slib.matches(f, pred))
    first = None
    for e in evs:
        tm, t1, g1, t2, g2, cls, new = e
        if 'c2' in (t1, t2):
            first = '%s+%s->%s' % (g1, g2, '.'.join(n for tg, n in new) or '()')
            break
    opener, data = None, []
    for e in evs:
        tm, t1, g1, t2, g2, cls, new = e
        if t2 == 'c3' and g2 == 'Ebar' and g1 == 'A':
            if 'A' in [n for tg, n in new]:
                data.append(t1)
            else:
                opener = (t1, cls)
                break
    return first, data, opener, same


if __name__ == '__main__':
    Lmin, Lmax = int(sys.argv[1]), int(sys.argv[2])
    gs = [int(z) for z in sys.argv[3].split(',')] if len(sys.argv) > 3 else \
        [102 + 84 * k for k in range(11)]
    C1S = [int(z) for z in sys.argv[4].split(',')] if len(sys.argv) > 4 else [38, 52]
    for g in gs:
        for c1 in C1S:
            for L in range(Lmin, Lmax + 1, 42):
                r = one(g, c1, L)
                if r is None:
                    continue
                first, data, opener, same = r
                good = same and opener is not None and opener[1] == c1
                print('g=%4d c1=%d L=%5d %-26s data=%d %-12s opener=%-12s %s%s' % (
                    g, c1, L, first, len(data), ','.join(data), opener,
                    'exact' if same else 'DIFF', '  GOOD' if good else ''), flush=True)
