"""A-family packets against the tape and the blanks: which classes cross,
the packet's shift, the imprint offset (outgoing Ebar minus outgoing
packet, mod 84), the char's tape-frame displacement, and what a packet
leaves in a blank, in the writer's frame (d = rel + offset of the crossing
relation).

python3 packets.py [A4 A2s ...]
"""
import sys
import tlib
import catalog
from st import LIB, canon


def eta(v):
    return 4 * v[0] + 15 * v[1]


def table(P, X):
    seen = catalog.classes(P, X)
    m = tlib.m_of(X)
    rows = []
    for c, (v1, v2, out, ok) in sorted(seen.items(), key=lambda z: tlib.phi(z[0]) % m):
        cl = tlib.phi(c) % m
        prods = []
        for n, v in out:
            rel = tlib.phi((v[0] - v1[0], v[1] - v1[1]))
            if LIB[n].fam == 'A':
                prods.append((n, 'shift', rel))
            else:
                prods.append((n, rel, eta((v[0] - v2[0], v[1] - v2[1]))))
        rows.append((cl, ok, prods))
    return rows


if __name__ == '__main__':
    for P in sys.argv[1:] or ['A4']:
        for X in ('Ebar', 'F', 'E4'):
            print('%s + %s' % (P, X))
            for cl, ok, prods in table(P, X):
                note = ''
                sh = [r for n, k, r in prods if k == 'shift']
                eb = [(r, e) for n, r, e in prods if n == 'Ebar' and r != 'shift']
                if len(sh) == 1 and len(eb) == 1 and len(prods) == 2:
                    note = '  imprint %d, char moves %d' % ((eb[0][0] - sh[0]) % 84, eb[0][1])
                print('   class %3d %s %s%s' % (cl, '' if ok else '[unsettled]', prods, note))
