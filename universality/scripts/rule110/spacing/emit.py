"""What a slow remnant R + the next char emits, read as a datum.

For every R in the loop slower than an Ebar and every class of R + Ebar
(exact, catalog): each product, with
  - for an Ebar: its L-shift (tape frame) and, if R also survives, R's
    displacement (is R a fixed filter?),
  - for an A: s = phi(Ebar in) - phi(A out) mod 84.  At the next char,
    d away (21 or 35 on an X tape), the A is at class s + d; s = 59 is
    the X state (crosses every X tape unchanged), s = 3 is Y (dies at the
    first 35).
  - the shift of each n (spacing step (3, 2)) on the class: which class
    the next spacing gives.

python3 emit.py
"""
import slib
import catalog
import st
from st import LIB

SLOW = ['C1', 'C2', 'C3', 'D1', 'D2', 'F']


def state(s):
    return {59: 'X', 3: 'Y'}.get(s, str(s))


if __name__ == '__main__':
    for R in SLOW:
        seen = catalog.classes(R, 'Ebar')
        # class step under moving the Ebar by (3, 2)
        step = {}
        for c, (v1, v2, out, ok) in seen.items():
            c2 = st.klass(R, v1, 'Ebar', (v2[0] + 3, v2[1] + 2))
            step[c] = c2
        print('%s + Ebar' % R)
        for c, (v1, v2, out, ok) in sorted(seen.items()):
            parts = []
            for n, v in out:
                if n == 'Ebar':
                    parts.append('Ebar dL=%d' % slib.Lsep((v[0] - v2[0], v[1] - v2[1])))
                elif n == R:
                    parts.append('%s d=%s' % (n, st.canon(R, (v[0] - v1[0], v[1] - v1[1]))))
                elif n in LIB and LIB[n].fam == 'A':
                    s = (slib.phi(v2) - slib.phi(v)) % 84
                    parts.append('%s s=%s' % (n, state(s)) if n == 'A' else '%s s=%d' % (n, s))
                else:
                    parts.append(n)
            print('  class %-9s -> next n: %-9s %s%s' % (c, step[c], ', '.join(parts),
                                                         '' if ok else '  [unsettled]'))
