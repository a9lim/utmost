"""The near field: B-family packets against a tight Ebar pair (two chars
16-32 cells apart, the spacing lane's stable pairs), every class, exact
CA.  Prints every outcome that keeps both chars, with its exhaust (left),
data (right) and junk, and counts the rest.

python3 near.py Lmin Lmax [seeds]
"""
import os
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tape                    # noqa: E402
import rlib                    # noqa: E402
import scan3                   # noqa: E402

tape.SEEDS['BwB'] = [('Bw10', (0, 0)), ('B', (1, 38))]


def stable_pair(L, d, T=300):
    items, t0, c, n = tape.build('B', [(L, d)], 0)
    chars = items[:2]
    f = rlib.slib.Field(chars, t0, margin=2 * T + 400, minsep=1)
    f.run(T)
    return bool(rlib.slib.matches(f, chars))


if __name__ == '__main__':
    Lmin, Lmax = int(sys.argv[1]), int(sys.argv[2])
    seeds = sys.argv[3].split(',') if len(sys.argv) > 3 else ['B', 'Bw10', 'P', 'BwB']
    cs = [(L, d) for L, d in scan3.configs(Lmin, Lmax) if stable_pair(L, d)]
    print('stable tight pairs:', len(cs), cs)
    for seed in seeds:
        cnt = Counter()
        for L, d in cs:
            done = set()
            for k in range(6):
                items, out, c, ncls = tape.run(seed, [(L, d)], 3500, k)
                if c in done:
                    continue
                done.add(c)
                Lm, E, R, U = rlib.split([(n, v) for n, v, ab in out])
                nE = sum(1 for n, v in E if n == 'Ebar')
                junk = [n for n, v in E if n != 'Ebar'] + [n for n, v in U]
                kept = nE == 2 and not junk
                cnt['kept' if kept else ('kept+junk' if nE == 2 else 'broken')] += 1
                if nE == 2:
                    ok, lines = tape.report(items, out)
                    print('  %-4s (%d,%2d) class %-8s exhaust %-12s data %-18s junk %-10s %s' % (
                        seed, L, d, c, ' '.join(n for n, v in Lm) or '-', ' '.join(n for n, v in R) or '-',
                        ' '.join(junk) or '-', lines[0] if ok else ''), flush=True)
        print('seed %s: %s' % (seed, dict(cnt)), flush=True)
