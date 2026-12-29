"""Which left-movers get through an A?  Registers the B-family and G-family
variants the cavity's reactions make (A + Bbar, Ebar + B, F + B, G1 + B,
E1 + B), then catalogs A against each of them and against the catalog
left-movers, and prints the classes in which a left-mover comes out.

python3 -I leftcat.py
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
import st          # noqa: E402
import catalog     # noqa: E402
from st import LIB  # noqa: E402

LEFT_FAMS = {'B', 'Bbar', 'E', 'Ebar', 'G', 'H'}


def products(g1, g2):
    seen = catalog.classes(g1, g2)
    out = set()
    for c, (v1, v2, o, ok) in seen.items():
        for n, v in o:
            out.add(n)
    return seen, out


def main():
    made = set()
    for a, b in [('A', 'Bbar'), ('Ebar', 'B'), ('F', 'B'), ('G1', 'B'), ('E1', 'B')]:
        seen, out = products(a, b)
        made |= {n for n in out if LIB[n].fam in LEFT_FAMS}
    lefts = ['B', 'Bbar', 'E1', 'E2', 'E3', 'Ebar', 'G1'] + sorted(made - {'B', 'Bbar', 'E1', 'E2', 'E3', 'Ebar', 'G1'})
    for L in lefts:
        seen = catalog.classes('A', L)
        thru = []
        for c, (v1, v2, o, ok) in sorted(seen.items()):
            lm = [n for n, v in o if LIB[n].fam in LEFT_FAMS]
            if lm:
                thru.append((c, ' '.join(n for n, v in o), ok))
        print('A + %-12s %s fam %-4s: %d classes, left-mover out in %d: %s' % (
            L, LIB[L].width, LIB[L].fam, len(seen), len(thru),
            '; '.join('%s %s%s' % (c, o, '' if ok else ' [unsettled]') for c, o, ok in thru)), flush=True)


if __name__ == '__main__':
    main()
