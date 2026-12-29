"""The read point as a transducer: uniform single-A leaders at gap g, the
first at class c1 against char 1; a unary tape read in pairs.  For each
within-pair spacing n (char 2 at Lbase + 42 n from char 1), followed by
`tail` pairs of known-good spacing: the route the pair takes, how many
leaders it uses, how many data cross the rest of the tape during it, and
the class and index of the leader that opens the next pair.  The exact CA
referees (cell-by-cell against the clean model).

python3 transducer.py g c1 [Lbase] [tail_n] [between_n]
"""
import sys
import slib
import readpt
import multi


def route(g, c1, n, Lb=1281, tail_n=5, between=5, tail=2, K=40):
    ns = [n] + [between, tail_n] * tail
    Ls = [Lb + 42 * m for m in ns]
    f, out, items = readpt.run(g, c1, K, Ls, extra=900)
    evs, objs, ok = multi.replay(items, K)
    pred = [(nm, v) for nm, v, tg in objs]
    same = ok and slib.matches(f, pred)
    # first event that is not leader-on-c1 absorption: the D1/C3/... + c2
    first = None
    for e in evs:
        tm, t1, g1, t2, g2, cls, new = e
        if t2 == 'c2' or t1 == 'c2':
            first = '%s+%s -> %s' % (g1, g2, ' '.join(n for tg, n in new) or '()')
            break
    # data during the pair: A's that cross c3 before the next pair opens
    opener = None
    data = set()
    for e in evs:
        tm, t1, g1, t2, g2, cls, new = e
        if t2 == 'c3' and g2 == 'Ebar' and g1 == 'A':
            names = [n for tg, n in new]
            if 'A' in names:
                data.add(t1)
            elif opener is None:
                opener = (t1, cls)
                break
    used = int(opener[0][1:]) if opener else None
    return first, sorted(data), opener, same


if __name__ == '__main__':
    g, c1 = int(sys.argv[1]), int(sys.argv[2])
    Lb = int(sys.argv[3]) if len(sys.argv) > 3 else 1281
    tail_n = int(sys.argv[4]) if len(sys.argv) > 4 else 5
    btw = int(sys.argv[5]) if len(sys.argv) > 5 else 5
    for n in range(10):
        first, data, opener, same = route(g, c1, n, Lb, tail_n, btw)
        print('n=%d  %-34s data during: %-14s next pair opened by %s  exact %s'
              % (n, first, ','.join(data) or '-', opener, 'agrees' if same else 'DIFFERS'))
