"""The A-family composites that remnant + char collisions emit, against an
Ebar: which classes cross, and whether they cross as themselves.  An
X tape (d in {21, 35}) is crossed unchanged by a packet P iff there is a
state s with s + 21 and s + 35 both crossing classes of P that return
P in a state with the same property.  Here: the crossing table and the
per-class outgoing state, so the X-tape question can be read off.

python3 composites.py
"""
import slib
import catalog
import st
from st import LIB

SLOW = ['C1', 'C2', 'C3', 'D1', 'D2', 'F']


def emitted():
    names = set()
    for R in SLOW:
        for c, (v1, v2, out, ok) in catalog.classes(R, 'Ebar').items():
            for n, v in out:
                if n in LIB and LIB[n].fam == 'A' and n != 'A':
                    names.add(n)
    return sorted(names)


if __name__ == '__main__':
    for P in emitted():
        seen = catalog.classes(P, 'Ebar')
        print('%s + Ebar (%d classes)' % (P, len(seen)))
        cross = {}
        for c, (v1, v2, out, ok) in sorted(seen.items()):
            cls = (slib.phi(v2) - slib.phi(v1)) % 84
            names = [n for n, v in out]
            s_out = None
            if sorted(names) == sorted(['Ebar', P]):
                vP = [v for n, v in out if n == P][0]
                s_out = (slib.phi(v2) - slib.phi(vP)) % 84
                cross[cls] = s_out
            print('  class %2d  %-28s%s%s' % (cls, ' '.join(names),
                                          '  crosses, s=%d' % s_out if s_out is not None else '',
                                          '' if ok else ' [unsettled]'))
        # X-tape closure: states s with both s+21, s+35 crossing and staying
        good = []
        for s in range(84):
            S = s
            okk = True
            for _ in range(6):
                if (S + 21) % 84 not in cross or (S + 35) % 84 not in cross:
                    okk = False
                    break
                S1 = cross[(S + 21) % 84]
                S2 = cross[(S + 35) % 84]
                if S1 != S2:
                    okk = False
                    break
                S = S1
            if okk:
                good.append(s)
        print('  states crossing every X tape as itself:', good or 'none')
