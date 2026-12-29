"""Item 3: can A-family data get past B-family left-movers?  Every
A-speed datum the reads emit (A, Aw12, Aw4, and the A~w10 / A~w12 variants
the near field makes) against every compact B (B, Bw2, Bw10, Bbar, Bhat),
every class.  A crossing would show the datum's own type among the
products beside the B's.

python3 cross_b.py
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rlib                    # noqa: E402
import catalog                 # noqa: E402
from rlib import LIB           # noqa: E402

# A-family variants seen in near.py: A~w10 (core 000100110111, from Ebar + Bhat
# and (B Bbar) + Ebar) and A~w12 (Ebar + Aw12 in class 34)
rlib.reg('Aw10', 'A', 10, '000100110111')

if __name__ == '__main__':
    data = ['A', 'Aw12', 'Aw4', 'Aw10']
    Bs = ['B', 'Bw2', 'Bw10', 'Bbar', 'Bhat']
    for a in data:
        for b in Bs:
            seen = catalog.classes(a, b)
            outs = {}
            for c, (v1, v2, out, ok) in sorted(seen.items()):
                key = ' '.join(n for n, v in out) or '(nothing)'
                outs.setdefault(key + ('' if ok else ' [unsettled]'), []).append(c)
            crossed = any(a in k.split() and b in k.split() for k in outs)
            print('%-5s + %-5s %d classes: %s%s' % (a, b, len(seen), '; '.join(
                '%s x%d' % (k, len(v)) for k, v in outs.items()), '   CROSSES' if crossed else ''))
