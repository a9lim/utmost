"""Item 1: the chemistry of B-speed packets against one Ebar, every class.

Closure from a seed packet: run Ebar + packet in every class; the
left-moving (B-speed) products of each outcome form the next packet, which
is run again.  Each transition is printed with the Ebar's displacement
(L, phi mod 84) if exactly one Ebar survives, the right-movers, and any
Ebar-speed or unknown junk.

python3 -I chem.py [seed] [depth]      seed: B (default), Bw10, Bbar, Bhat
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rlib  # noqa: E402
import st
from rlib import LIB


def describe(vE, out):
    Lm, E, R, U = rlib.split(out)
    eb = [(n, v) for n, v in E if n == 'Ebar']
    junkE = [n for n, v in E if n != 'Ebar']
    if len(eb) == 1:
        d = (eb[0][1][0] - vE[0], eb[0][1][1] - vE[1])
        keep = 'Ebar kept dL=%d dphi=%d' % (rlib.Lval(d), rlib.phi(d) % 84)
    else:
        keep = 'Ebars out: %d' % len(eb)
    return Lm, keep, [n for n, v in R], junkE + [n for n, v in U]


def closure(seed, depth, maxpk=60):
    keys = {}
    queue = [(seed, 0)]
    trans = []
    while queue:
        pk, dep = queue.pop(0)
        k = rlib.packet_key(pk)
        if k in keys:
            continue
        name = 'P%d' % len(keys)
        keys[k] = name
        names = ' '.join(n for n, v in pk)
        print('%s = [%s]  key %s' % (name, names, k), flush=True)
        try:
            seen = rlib.vs_ebar(pk)
        except ValueError as e:
            print('   skip', e)
            continue
        for c, (vE, out, ok) in sorted(seen.items()):
            Lm, keep, R, junk = describe(vE, out)
            nxt = '-'
            if Lm:
                try:
                    kk = rlib.packet_key(Lm)
                    nxt = keys.get(kk, '[%s]' % ' '.join(n for n, v in Lm))
                except ValueError:
                    nxt = '[%s]' % ' '.join(n for n, v in Lm)
            print('   class %-8s -> left %-22s %-28s right %-18s junk %s%s' % (
                c, nxt, keep, ' '.join(R) or '-', ' '.join(junk) or '-', '' if ok else '  UNSETTLED'), flush=True)
            trans.append((name, c, Lm, keep, R, junk, ok))
            if Lm and dep + 1 < depth and len(keys) < maxpk and ok:
                try:
                    rlib.packet_key(Lm)
                    queue.append((Lm, dep + 1))
                except ValueError:
                    pass
    return keys, trans


if __name__ == '__main__':
    seed = sys.argv[1] if len(sys.argv) > 1 else 'B'
    depth = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    closure([(seed, (0, 0))], depth)
