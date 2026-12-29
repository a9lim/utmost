"""Item 2's first test, exact CA: does any 3-char tape survive one B?

c2-c3 separation from a list, c1-c2 over every ether-consistent (L, d)
with L in [Lmin, Lmax] (both B classes).  Prints, per (c2-c3), how many
configurations keep all three chars, and the outcome counts.

python3 scan3.py Lmin Lmax 'L:d,L:d,...' [seed]
"""
import os
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tape                    # noqa: E402
import slib                    # noqa: E402


def configs(Lmin, Lmax):
    pv = slib.pair_vectors(Lmin, Lmax)
    out = []
    for d, ws in pv.items():
        for w in ws:
            out.append((slib.Lsep(w), d))
    return sorted(out)


if __name__ == '__main__':
    Lmin, Lmax = int(sys.argv[1]), int(sys.argv[2])
    outer = [tuple(int(z) for z in p.split(':')) for p in sys.argv[3].split(',')]
    seed = sys.argv[4] if len(sys.argv) > 4 else 'B'
    cs = configs(Lmin, Lmax)
    for o in outer:
        cnt = Counter()
        kept = []
        for (L, d) in cs:
            for k in (0, 1):
                T = 3000 + (L + o[0]) // 4
                try:
                    items, out, c, ncls = tape.run(seed, [(L, d), o], T, k)
                except ValueError:
                    cnt['nobuild'] += 1
                    continue
                ok, lines = tape.report(items, out)
                nE = sum(1 for n, v, ab in out if n == 'Ebar')
                cnt['Ebars out %d' % nE] += 1
                if ok:
                    kept.append((L, d, k, lines))
        print('c2-c3 = %s: %d configs x 2 classes; %s' % (o, len(cs), dict(cnt)), flush=True)
        for L, d, k, lines in kept:
            print('   KEPT c1-c2 = (%d, %d) class %d: %s' % (L, d, k, ' | '.join(lines)), flush=True)
