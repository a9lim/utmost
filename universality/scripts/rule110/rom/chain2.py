"""Near field, chained: does a catalytic pair transit survive a second
pair?  Tape: pair (Lp, dp), a gap over every ether-consistent (L, d) in
[Lmin, Lmax], pair (Lp, dp); the seed enters from the right in every
class.  Counts configurations keeping all four chars, and prints those.

python3 chain2.py SEED Lp:dp Lmin Lmax
"""
import os
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tape                    # noqa: E402
import rlib                    # noqa: E402
import scan3                   # noqa: E402

if __name__ == '__main__':
    seed = sys.argv[1]
    Lp, dp = (int(z) for z in sys.argv[2].split(':'))
    Lmin, Lmax = int(sys.argv[3]), int(sys.argv[4])
    cnt = Counter()
    for L, d in scan3.configs(Lmin, Lmax):
        done = set()
        for k in range(6):
            seps = [(Lp, dp), (L, d), (Lp, dp)]
            try:
                items, out, c, ncls = tape.run(seed, seps, 4000 + L // 3, k)
            except ValueError:
                cnt['nobuild'] += 1
                break
            if c in done:
                continue
            done.add(c)
            Lm, E, R, U = rlib.split([(n, v) for n, v, ab in out])
            nE = sum(1 for n, v in E if n == 'Ebar')
            junk = [n for n, v in E if n != 'Ebar'] + [n for n, v in U]
            cnt['Ebars %d%s' % (nE, '+junk' if junk else '')] += 1
            if nE == 4:
                ok, lines = tape.report(items, out)
                print('  gap (%d,%d) class %s: exhaust %s data %s junk %s | %s' % (
                    L, d, c, ' '.join(n for n, v in Lm) or '-', ' '.join(n for n, v in R) or '-',
                    ' '.join(junk) or '-', lines[0]), flush=True)
    print(seed, (Lp, dp), dict(cnt))
