"""One-shot reflectors in a converter's stream (the switch lane).

An object X that is not a crossing left-mover (C1, C2, F, E-family ...) is
spliced into the stream at every ES window of NG gaps past D and every time
phase, as arrive.py does for Ebars.  The stream turns it into something;
when that is a free Ebar, its key (r, psi, mu) is read the first time it is
seen free.  Then the converter's fate at time T after the insertion: the
gaps of the single As it emits (E3: 160; (5): 532/533/535), or 'raw' when
the front's raw stream reaches past the converter's place.

python3 -I refl.py STATE JUNK PT PX T0 X D NG T [Tkey]
"""
import os, sys
from fractions import Fraction
from collections import Counter, defaultdict
Q3 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'q3')
sys.path.insert(0, Q3)
import arrive as AR
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import convlib as C
import stphased
if os.environ.get("STPH"): stphased.install(os.environ["STPH"].split(","))


def first_ebar(E, y, n1, t_from, t_to, every=20):
    """Key of the first free Ebar right of the converter, or None."""
    t = t_from
    while t < t_to:
        for _ in range(every):
            y = C.stepw(y)
        t += every
        xs = int(E.lo + E.PS[1] / E.PS[0] * (t - E.T0))
        zs = AR.ident(y, n1, t, xs + 60, xs + 3000)
        for z in zs:
            if z[0] == 'Ebar' and z[1] is not None:
                k, _ = E.key('Ebar', z[1], z[2][0], t)
                return k, t, z[2][0] - xs, y
    return None, t, None, y


def fate(E, y, n1, t):
    """'E3' / '(5)' / 'raw' / other, from the first single As right of the
    front's raw stream near the converter's predicted place."""
    loc = int(E.lo + E.PS[1] / E.PS[0] * (t - E.T0))
    ids = AR.ident(y, n1, t, loc - 4000, loc + 6000)
    objs = [('S' if C.is_stream(z[0]) else z[0], z[2][0] - loc) for z in ids]
    k = 0
    while k < len(objs) and objs[k][0] == 'S':
        k += 1
    edge = objs[k - 1][1] if k else None
    xs = [x for nm, x in objs[k:] if nm == 'A'][:9]
    g = [b - a for a, b in zip(xs, xs[1:])]
    if edge is not None and edge > 200:
        return 'dead', edge, g
    if not g:
        return 'none', edge, g
    s = set(g)
    if s <= {160}:
        return 'E3', edge, g
    if s <= {532, 533, 535}:
        return '(5)', edge, g
    if s <= {1280}:
        return 'div8', edge, g
    return 'mixed', edge, g


def main():
    state = int(sys.argv[1]); junk = sys.argv[2]
    PT, PX, T0 = map(int, sys.argv[3:6]); X = sys.argv[6]
    D, NG, T = int(sys.argv[7]), int(sys.argv[8]), int(sys.argv[9])
    Tkey = int(sys.argv[10]) if len(sys.argv) > 10 else 3000
    T0S = [T0 + int(a) for a in os.environ.get('T0OFF', '0').split(',')]
    jobs = []
    for t0 in T0S:
        E = AR.Engine(state, junk, PT, PX, t0, L=T + D + 1100 * NG + 4000)
        cs = AR.candidates(E, X, D, NG)
        print('T0 %d engine [%d, %d], m=%d, %d placements of %s' % (t0, E.lo, E.hi, E.m, len(cs), X), flush=True)
        stride = int(os.environ.get('STRIDE', '1'))
        jobs += [(E, c) for c in sorted(cs, key=lambda c: c[6])][::stride]
    tally = Counter()
    want = os.environ.get('WANT')        # 'psi:res1,res2' : run fates only for these
    for E, c in jobs:
        y, n1 = AR.splice(E, c)
        k, tk, dx, y = first_ebar(E, y, n1, E.T0, E.T0 + Tkey)
        if want:
            wp, wr = want.split(':')
            if k is None or k[1] != int(wp) or str(k[2] % 12) not in wr.split(','):
                tally[(None if k is None else (k[1], str(k[2] % 12)), 'skipped')] += 1
                continue
        y = AR.run_from(y, T - (tk - E.T0))
        f, edge, g = fate(E, y, n1, E.T0 + T)
        kk = None if k is None else (k[1], k[2] % 12)
        tally[(None if k is None else k[1], f)] += 1
        print(X, 'T0', E.T0, 'k', c[1], 'xkey', c[5], 'dist', c[6], '| Ebar', k, 'at', tk - E.T0 if k else None,
              '| psi,mu%12', kk, '| fate', f, edge, g[:4], flush=True)
    for kk, nn in sorted(tally.items(), key=str):
        print(kk, nn)


if __name__ == '__main__':
    main()
