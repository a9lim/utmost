"""Is the receiver loop closed under A-family collisions?  For each
A-family packet P and each object X in the loop set, every class of
P + X (catalog, isolated two-body): products outside the loop, A-family
(passing) and B-family (shed leftward, tape-frame left-movers) are
reported.  If none appear, a tape char hit only by A-family objects from
the left is never deleted in the clean model: it can only cycle.

python3 closure.py
"""
import tlib  # sets sys.path
import catalog
from st import LIB

LOOP = ['Ebar', 'E2', 'E1', 'D1', 'D2', 'C1', 'C2', 'C3', 'F', 'E3', 'E4']
PACKETS = ['A', 'A2s', 'A3s', 'A4s', 'A4']


def fam(n):
    return LIB[n].fam if n in LIB else '?'


if __name__ == '__main__':
    escapes = 0
    for P in PACKETS:
        for X in LOOP:
            seen = catalog.classes(P, X)
            for c, (v1, v2, out, ok) in seen.items():
                names = [n for n, v in out]
                bad = [n for n in names if n not in LOOP and fam(n) not in ('A', 'B', 'Bbar')]
                loopish = [n for n in names if n in LOOP]
                tag = ''
                if not ok:
                    tag = 'UNSETTLED'
                elif bad:
                    tag = 'ESCAPE %s' % bad
                elif not loopish:
                    tag = 'DELETED (no loop object left)'
                if tag:
                    escapes += 1
                    print('%-4s + %-5s class %-10s %-40s %s' % (P, X, c, ' '.join(names), tag))
    print('non-closed outcomes:', escapes)
