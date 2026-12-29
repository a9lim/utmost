"""A C3 cavity born from free gliders, followed in the phase-exact model and
in Rule 110.

The first derivation of the seed (every relative placement free, symb.py)
that reaches depth D picks a coset of placements; for C2,Bhat,C2 it runs
C2 Bhat C2 -> E2 C2 A_w12n13 C2 -> E2 C2 F -> E2 Bbar_w8n25 F C1 ->
C3 A_w4n12 A F C1, the cavity (cavity.py), and deeper D means more turns of
it.  The point z of that coset is then run in time order with exact world
lines (cycles.timed: events, end, causality, C3 bounces) and, for T > 0, in
Rule 110 from 200 steps before the first meeting (st.Field, whole row), the
C world lines recorded as they change.

python3 -I born.py BASE.pkl COMP.pkl SEED D z1,z2,... [T]

Seen: C2,Bhat,C2 at D = 14, z = 2,2,2,2 (C2 (0, 0), Bhat (5, -31),
C2 (4, 222)): 18 events, 2 bounces, causal; Rule 110 (T = 60000) bounces
the C3 twice, 1,250 cells left of the seed, and ends as predicted.  At
D = 26, z = 0,0,0,-3 (the right C2 at 9,258): 27 events, 5 bounces; the
cavity is born 55,000 cells left after a long chase, and Rule 110 confirms
its birth and first bounce within T = 400000.
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wl                     # noqa: E402
import symb                   # noqa: E402
import cycles                 # noqa: E402
import st                     # noqa: E402


def first_deep(m, sy, names, D):
    """The seed objects on the coset of the first derivation reaching D."""
    seed = symb.seed_free(m, names)
    found = []

    def go(w, sd, d):
        if d >= D:
            found.append(sd)
            return
        for i in range(len(w) - 1):
            if not m.approaching(w[i].n, w[i + 1].n):
                continue
            for cls, z0, K in sy.branches(w[i], w[i + 1]):
                w2 = [o.sub(z0, K) for o in w]
                pr = sy.fire(w2[i], w2[i + 1], cls)
                if pr is None:
                    continue
                go(w2[:i] + pr + w2[i + 2:], [o.sub(z0, K) for o in sd], d + 1)
                if found:
                    return

    go(list(seed), list(seed), 0)
    return found[0] if found else None


def bounces(m, conc, n):
    cur, b = list(conc), 0
    for _ in range(n):
        cand = [(cycles.meet(m, cur[i][0], cur[i][1], cur[i + 1][0], cur[i + 1][1]), i)
                for i in range(len(cur) - 1) if m.approaching(cur[i][0], cur[i + 1][0])]
        tm, i = min(cand)
        p = m.fire(cur[i][0], cur[i][1], cur[i + 1][0], cur[i + 1][1])
        b += cur[i][0] == 'C3' and p[0][0] == 'C3'
        cur = cur[:i] + p + cur[i + 2:]
    return b


if __name__ == '__main__':
    m = wl.Model(sys.argv[1:3])
    sy = symb.Symb(m)
    names, D = sys.argv[3].split(','), int(sys.argv[4])
    z = tuple(int(a) for a in sys.argv[5].split(','))
    T = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    sd = first_deep(m, sy, names, D)
    conc = [(o.n, m.canon(o.n, o.at(z))) for o in sd]
    n, end, ac = cycles.timed(m, conc, cap=3000)
    print('placement', conc)
    print('phase-exact, time order: %d events, %d C3 bounces, %s, %s' % (
        n, bounces(m, conc, n), end, 'causal' if ac is None else 'ACAUSAL at event %d' % ac))
    if T:
        t1 = min(cycles.meet(m, conc[i][0], conc[i][1], conc[i + 1][0], conc[i + 1][1])
                 for i in range(len(conc) - 1) if m.approaching(conc[i][0], conc[i + 1][0]))
        t0 = int(t1) - 200
        f = st.Field(conc, t0, margin=T + 200)
        cs = []
        while f.t < t0 + T:
            f.run(200)
            c = tuple(v for nm, v, ab in f.identify(lo=0, hi=f.W) if nm.startswith('C') and v)
            if not cs or c != cs[-1]:
                cs.append(c)
        print('Rule 110: C world lines as they change:', cs)
