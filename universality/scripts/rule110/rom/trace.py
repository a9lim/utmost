"""Trace a tape run: identify() every `dt` steps (defect list with cell
ranges), relative to the leftmost Ebar's world line.

python3 trace.py SEED 'L:d,...' T dt [k]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tape                    # noqa: E402
import slib                    # noqa: E402
import st                      # noqa: E402

if __name__ == '__main__':
    seed = sys.argv[1]
    seps = [tuple(int(z) for z in p.split(':')) for p in sys.argv[2].split(',')]
    T, dt = int(sys.argv[3]), int(sys.argv[4])
    k = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    items, t0, c, ncls = tape.build(seed, seps, k)
    f = slib.Field(items, t0, margin=2 * T + 800, minsep=1)
    t = 0
    while t <= T:
        out = f.identify(lo=f.trust + 2, hi=f.W - f.trust - 2)
        x0 = st.core_at('Ebar', items[0][1], f.t)[0]
        print('t=%5d  ' % t + '  '.join('%s[%d,%d]' % (n, a - x0, b - x0) for n, v, (a, b) in out))
        f.run(dt)
        t += dt
