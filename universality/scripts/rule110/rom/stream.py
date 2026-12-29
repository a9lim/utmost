"""Item 2 with a stream: N B's at a uniform spacing S = (77, -20) + j (3, 2)
(the gun's B spacing, 18.5 cells, plus j ether vectors of 3.5 cells each)
into a tape, exact CA.  Prints, every `dt` steps, the Ebars' separations
(L, d) and the other defects in the window, so the tape's state after
each pass can be read off.

python3 stream.py 'L:d,...' N j T dt [k]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tape                    # noqa: E402
import slib                    # noqa: E402
import st                      # noqa: E402
from rlib import phi, Lval     # noqa: E402


def build(seps, N, j, k=0, gap=40):
    items, t0, c, n = tape.build('B', seps, k, gap)
    chars, (bn, b0) = items[:-1], items[-1]
    S = (77 + 3 * j, -20 + 2 * j)
    Bs = [('B', st.canon('B', (b0[0] + i * S[0], b0[1] + i * S[1]))) for i in range(N)]
    return chars + Bs, t0


if __name__ == '__main__':
    seps = [tuple(int(z) for z in p.split(':')) for p in sys.argv[1].split(',')]
    N, j, T, dt = (int(z) for z in sys.argv[2:6])
    k = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    items, t0 = build(seps, N, j, k)
    t_now = max(v[0] for n, v in items)
    f = slib.Field(items, t_now, margin=2 * T + 800, minsep=1)
    t = 0
    while t <= T:
        out = f.identify()
        eb = [(n, v, ab) for n, v, ab in out if n == 'Ebar']
        sp = []
        for (n1, v1, a1), (n2, v2, a2) in zip(eb, eb[1:]):
            w = (v2[0] - v1[0], v2[1] - v1[1])
            sp.append('(%d,%d)' % (Lval(w), phi(w) % 84))
        nB = sum(1 for n, v, ab in out if n == 'B')
        others = [n for n, v, ab in out if n not in ('Ebar', 'B')]
        print('t=%6d  Ebars %d seps %s  B %d  other %s' % (t, len(eb), ' '.join(sp), nB, ' '.join(others)), flush=True)
        f.run(dt)
        t += dt
