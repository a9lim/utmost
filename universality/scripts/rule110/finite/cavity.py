"""The C3 cavity: C3 A_w4n12 Ebar -> C3 Bbar_w10n19 F -> C3 A_w4n12 A F ->
C3 A_w4n12 Ebar, a ping-pong between a C3 mirror on the left and an F/Ebar
mirror on the right, found by loops.py once it reported pure cycles.

  coset    the placements (symb.py) on which the cycle's classes repeat for
           T turns, as affine maps of four free parameters z1..z4
  timed    from the coset point (0, z, 0, 0), events in time order with
           exact world lines (wl.py; the chain has one approaching pair at a
           time, so the order is forced): C3 -> C3 bounces, end, causality
  ca       the same placement run in Rule 110 itself (st.Field, whole row),
           C world lines recorded as they change

python3 -I cavity.py BASE.pkl COMP.pkl coset T
python3 -I cavity.py BASE.pkl COMP.pkl timed z [z ...]
python3 -I cavity.py BASE.pkl COMP.pkl ca z

The coset's width parameter is z2 (the first meeting's distance from the
C3, printed, is linear in z2); z1, z3, z4 move nothing that matters (the
period of A, and joint shifts that keep every class).  Found: the first
meeting is 2,916 |z2| + 11 cells right of the C3; a turn takes z2 to
2 z2 / 3 (the cavity shrinks to 2/3), which stays on the coset exactly
when 3 | z2, so the C3 bounces 6 + v_3(z2) times (each moves it 50 cells
left) before the classes drift and it ends in B E1 C1 or E1 C2.  z2 >= 0
is acausal (z2 = 0 repeats for ever in the any-order model).
"""
import os
import sys
import time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wl                     # noqa: E402
import symb                   # noqa: E402
import st                     # noqa: E402
import cycles                 # noqa: E402

CYCLE = [(1, ('A_w4n12', 'Ebar'), ('Bbar_w10n19', 'F')),
         (0, ('C3', 'Bbar_w10n19'), ('C3', 'A_w4n12', 'A')),
         (2, ('A', 'F'), ('Ebar',))]


def coset(m, sy, turns):
    seed = symb.seed_free(m, ['C3', 'A_w4n12', 'Ebar'])
    last = None
    for t, live in cycles.follow(sy, seed, CYCLE, turns):
        print('turn %d: %d cosets' % (t, len(live)))
        last = live
    return last


def placement(m, sd, z):
    return [(o.n, m.canon(o.n, o.at(z))) for o in sd]


if __name__ == '__main__':
    m = wl.Model(sys.argv[1:3])
    sy = symb.Symb(m)
    mode = sys.argv[3]
    live = coset(m, sy, int(sys.argv[4]) if mode == 'coset' else 6)
    # the coset holding the first one's (0, 0, 0, 0): a fixed representative
    w, sd = live[0]
    if mode == 'coset':
        for o in sd:
            print('  %-8s c = %s, A = %s' % (o.n, o.c, o.A))
        sys.exit(0)
    for zs in sys.argv[4:]:
        z = (0, int(zs), 0, 0)
        word = placement(m, sd, z)
        if mode == 'timed':
            wt = [(n, v, None) for n, v in word]
            n, end, ac = cycles.timed(m, word, cap=5000)
            # count C3 -> C3 bounces by replaying
            bounces, cur = 0, [(nm, v) for nm, v in word]
            for _ in range(n):
                cand = [(cycles.meet(m, cur[i][0], cur[i][1], cur[i + 1][0], cur[i + 1][1]), i)
                        for i in range(len(cur) - 1) if m.approaching(cur[i][0], cur[i + 1][0])]
                tm, i = min(cand)
                p = m.fire(cur[i][0], cur[i][1], cur[i + 1][0], cur[i + 1][1])
                if cur[i][0] == 'C3' and p and p[0][0] == 'C3':
                    bounces += 1
                cur = cur[:i] + p + cur[i + 2:]
            tm = cycles.meet(m, 'A_w4n12', word[1][1], 'Ebar', word[2][1])
            xw = float(word[1][1][1] + (tm - word[1][1][0]) * m.vel('A_w4n12'))
            # the cavity's width at every turn: distance of each A_w4n12 + Ebar meeting from the C3
            widths, cur = [], [(nm, v) for nm, v in word]
            for _ in range(n):
                cand = [(cycles.meet(m, cur[i][0], cur[i][1], cur[i + 1][0], cur[i + 1][1]), i)
                        for i in range(len(cur) - 1) if m.approaching(cur[i][0], cur[i + 1][0])]
                tm, i = min(cand)
                c3 = [o for o in cur if o[0] == 'C3']
                if (cur[i][0], cur[i + 1][0]) == ('A_w4n12', 'Ebar') and c3:
                    widths.append(int((cur[i][1][1] + (tm - cur[i][1][0]) * m.vel('A_w4n12'))
                                      - (c3[0][1][1] + (tm - c3[0][1][0]) * m.vel('C3'))))
                cur = cur[:i] + m.fire(cur[i][0], cur[i][1], cur[i + 1][0], cur[i + 1][1]) + cur[i + 2:]
            print('z2 = %d: first meeting %.0f cells right of the C3; %d events, %d C3 bounces, %s, %s' % (
                int(zs), xw, n, bounces, end, 'causal' if ac is None else 'ACAUSAL at event %d' % ac),
                flush=True)
            print('    widths per turn:', widths, flush=True)
        else:
            vA, vE = word[1][1], word[2][1]
            tA0 = int(vA[0] + (0 - vA[1]) * Fr(3, 2))      # A leaves the C3
            width = abs(int(zs)) * 2916 + 100
            T = width * 12
            t1 = time.time()
            f = st.Field(word, tA0 + 60, margin=T + 200)
            cx, spread = [], width
            while f.t < tA0 + 60 + T:
                f.run(2000 if spread > 3000 else 40)
                ids = f.identify(lo=0, hi=f.W)
                xs = [ab[0] for n, v, ab in ids if abs(ab[0] - 200) < width + 400]
                spread = (max(xs) - min(xs)) if xs else 0
                cs = [v[1] for n, v, ab in ids if n.startswith('C') and v]
                if cs and (not cx or cs[0] != cx[-1]):
                    cx.append(cs[0])
            print('z2 = %s: C world lines in turn: %s (%.0f s)' % (zs, cx, time.time() - t1))
