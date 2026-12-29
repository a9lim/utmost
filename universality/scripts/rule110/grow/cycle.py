"""A read-and-write cycle run long, clean model with tags, checked against
the exact CA: leaders at gap g, a tape of separations n (L = 273 + 42 n),
uniform F blanks (class cB, gap cells apart).  Prints the reads (remnant +
char events), the writes (datum + blank -> char), and at the end the
separations of all chars left, in tape order, as n values.

python3 cycle.py g c1 K n1,m1,n2,... cB gap nB [exact]
"""
import sys
import glib
import multi
import slib


def fmt(e):
    tm, t1, g1, t2, g2, cls, new = e
    return 't=%6d  %s:%s + %s:%s%s -> %s' % (tm, t1, g1, t2, g2,
                                           '' if cls is None else ' [%d]' % cls,
                                           ' '.join('%s:%s' % (tg, n) for tg, n in new) or '()')


def chars_left(objs):
    eb = [(tg, v) for n, v, tg in objs if n == 'Ebar']
    out = []
    for (t1, v1), (t2, v2) in zip(eb, eb[1:]):
        w = (v2[0] - v1[0], v2[1] - v1[1])
        out.append((t1, t2, glib.nval(slib.Lsep(w)), slib.phi(w) % 84))
    return eb, out


def go(g, c1, K, ns, cB, gap, nB, exact=False, quiet=False, maxev=20000):
    Ls = [273 + 42 * n for n in ns]
    items, t0 = glib.cycle_items(g, c1, K, Ls, cB=cB, nB=nB, gap_cells=gap)
    evs, objs, ok = multi.replay(items, K, maxev=maxev)
    if not quiet:
        for e in evs:
            tm, t1, g1, t2, g2, cls, new = e
            # keep reads and writes, drop exhaust eating leaders and plain crossings
            if g2 in ('B', 'Bbar') or g2.startswith('B~'):
                continue
            if g1 == 'A' and g2 == 'Ebar' and cls in (10, 24, 66, 80):
                continue
            print(fmt(e))
    eb, sp = chars_left(objs)
    res = {'ok': ok, 'evs': evs, 'objs': objs, 'seps': sp}
    if exact:
        tend = max(e[0] for e in evs) + 1500
        f, out = glib.run(items, tend - t0 + 0, t0)
        pred = [(nm, v) for nm, v, tg in objs]
        res['exact'] = bool(ok and slib.matches(f, pred))
    return res


if __name__ == '__main__':
    g, c1, K = map(int, sys.argv[1:4])
    ns = [int(z) for z in sys.argv[4].split(',')]
    cB, gap, nB = map(int, sys.argv[5:8])
    ex = sys.argv[8:9] == ['exact']
    r = go(g, c1, K, ns, cB, gap, nB, exact=ex)
    print('clean settled:', r['ok'], ' exact:', r.get('exact'))
    print('final:', ' '.join('%s:%s' % (tg, n) for n, v, tg in r['objs'] if n != 'A'))
    print('chars left (left tag, right tag, n, d):')
    for x in r['seps']:
        print('   ', x)
