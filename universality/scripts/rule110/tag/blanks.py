"""Every catalog left-mover as a blank for single-A data: for each class,
the products, and for those that contain one Ebar, its fresh d in the
writer's frame (d = rel + 217 mod 84 when the A is absorbed; d = the A's
shift when it passes and the Ebar sits at the imprint offset 35).  An X
datum keeps a fresh d in {21, 35, 49} crossable (49 becomes 21); a Y
datum keeps {21, 63, 77}.

python3 blanks.py
"""
import tlib
import catalog
from st import LIB

X_OK = {21: 21, 35: 35, 49: 21}
Y_OK = {21: 21, 63: 63, 77: 21}

if __name__ == '__main__':
    names = ['F', 'E3', 'E4', 'E5', 'E6', 'E7', 'E8', 'G1', 'Bbar']
    for X in names:
        seen = catalog.classes('A', X)
        m = tlib.m_of(X)
        for c, (v1, v2, out, ok) in sorted(seen.items(), key=lambda z: tlib.phi(z[0]) % m):
            cl = tlib.phi(c) % m
            prods = [(n, tlib.phi((v[0] - v1[0], v[1] - v1[1]))) for n, v in out]
            As = [r for n, r in prods if LIB[n].fam == 'A']
            Es = [r for n, r in prods if n == 'Ebar']
            rest = [n for n, r in prods if LIB[n].fam != 'A' and n != 'Ebar']
            d = None
            if len(Es) == 1 and not As:
                d = (Es[0] + 217) % 84
            elif len(Es) == 1 and len(As) == 1 and (Es[0] - As[0]) % 84 == 35:
                d = As[0] % 84
            tag = ''
            if d is not None:
                tag = 'd=%d  X:%s Y:%s%s' % (d, X_OK.get(d, '-'), Y_OK.get(d, '-'),
                                            ('  + ' + ' '.join(rest)) if rest else '')
            print('%-5s class %3d  %-50s %s' % (X, cl, ' '.join('%s@%d' % p for p in prods)
                                                or '(nothing)', tag))
