"""Two Ebars at every separation, crossed by one packet at every class.

For each d (phase difference, mod 84) and each configuration w of Ebar2
against Ebar1 (one every 2.8 cells, tightest first), and each class c of
the packet at Ebar1: the exact CA against the clean model (slib.clean).
First, whether the pair alone is a stable pair at all.

python3 pairs.py PACKET Lmax [d,...]   (PACKET: A, A2s, A4, ...; Lmax in
                                        L units, 15 per cell)
Output lines:
  d  L  sep  c  label  exact-products  [clean: predicted-products]
label: same | DIFF | pred-overlap | clean-unsettled | ...
Products: A-family as name+eps (exact phi shift against the incoming
packet), Ebar-speed ones as name:L (L against Ebar1's reference), others
as name@phi mod m (against the packet).
"""
import sys
import slib
import st
from st import LIB

E_SPEED = -4 / 15


def stable_pair(v1, v2, T=150):
    """True, or the reason it is not a pair: 'overlap' (cores touch at
    every phase we tried) or 'interacts: <what it becomes>'."""
    for t0 in range(max(v1[0], v2[0]), max(v1[0], v2[0]) + 30):
        try:
            f = slib.Field([('Ebar', v1), ('Ebar', v2)], t0,
                           margin=2 * T + 1400, minsep=1)
            break
        except ValueError:
            continue
    else:
        return 'overlap'
    f.run(T)
    if slib.matches(f, [('Ebar', v1), ('Ebar', v2)]):
        return True
    f.run(500)
    return 'interacts: ' + fmt([(n, v) for n, v, ab in f.identify()], (0, 0), v1)


def fmt(objs, vP, v1):
    out = []
    for n, v in sorted(objs, key=lambda gv: slib.ref_x(gv[0], gv[1], 3000) if gv[1] else 0):
        if v is None:
            out.append(n)
            continue
        G = LIB[n]
        if G.fam == 'A':
            out.append('%s%+d' % (n, slib.phi(v) - slib.phi(vP)))
        elif abs(G.d / G.p - E_SPEED) < 1e-9:
            out.append('%s:%d' % (n, slib.Lsep((v[0] - v1[0], v[1] - v1[1]))))
        else:
            out.append('%s@%d' % (n, (slib.phi(v) - slib.phi(vP)) % slib.m_of(n)))
    return ' '.join(out)


def packet_for_class(P, c, vE):
    """Packet P at class c against vE: for A-family packets c is phi(vE) -
    phi(v_P) mod 84 (the A's convention)."""
    if P == 'A':
        return slib.A_for_class(c, vE)
    # other A-family packets: phi exact as well; choose phi(vP) = phi(vE) - c - 84k
    vA = slib.A_for_class(c, vE, back=260)
    return vA


def classes_for(P):
    # all A-family packets have period (3, 2): 84 classes mod the joint
    # lattice, 6 of them ether-consistent; which 6 depends on the packet's
    # width.
    G = LIB[P]
    vE = (0, 0)
    cs = []
    for c in range(84):
        vP = slib.A_for_class(c, vE, back=260)
        if (st.left_phase(P, vP) + G.width) % 14 == st.left_phase('Ebar', vE):
            cs.append(c)
    return cs


def run(P, Lmax, ds=None, Lmin=0):
    v1 = (0, 0)
    W = slib.pair_vectors(Lmin, Lmax)
    cs = classes_for(P)
    print('# packet %s, classes %s' % (P, cs), flush=True)
    for d in sorted(W):
        if ds and d not in ds:
            continue
        for w in W[d]:
            v2 = w
            L = slib.Lsep(w)
            sp = stable_pair(v1, v2)
            if sp is not True:
                print('%2d %5d %6.1f  -  not-a-pair %s' % (d, L, L / 15, sp), flush=True)
                continue
            for c in cs:
                vP = packet_for_class(P, c, v1)
                items = [(P, vP), ('Ebar', v1), ('Ebar', v2)]
                try:
                    f, out = slib.exact(items)
                except ValueError as e:
                    print('%2d %5d %6.1f %2d  build-fail %s' % (d, L, L / 15, c, e))
                    continue
                lab, pred, ev = slib.label(items, f)
                line = '%2d %5d %6.1f %2d  %-12s %s' % (d, L, L / 15, c, lab, fmt([(n, v) for n, v, ab in out], vP, v1))
                if lab != 'same':
                    line += '   [clean: %s]' % fmt(pred, vP, v1)
                print(line, flush=True)


if __name__ == '__main__':
    P = sys.argv[1]
    Lmax = int(sys.argv[2])
    ds = [int(z) for z in sys.argv[3].split(',')] if len(sys.argv) > 3 else None
    run(P, Lmax, ds)
