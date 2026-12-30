"""f4follow.py over many insertions: every `arrive.py check` line of an F4
check file whose outcome matches, followed to times T1,T2,...

    python3 -I f4batch.py CHECK.txt OUTCOMES T1,T2,... [LEFT RIGHT] [STRIDE]
OUTCOMES: comma list of check outcomes to follow (dead, same, shift), or all.
"""
import os
import re
import sys
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import f4follow as FF        # noqa: E402

if __name__ == '__main__':
    path, want = sys.argv[1], sys.argv[2]
    TS = [int(a) for a in sys.argv[3].split(',')]
    lw = int(sys.argv[4]) if len(sys.argv) > 4 else 30000
    rw = int(sys.argv[5]) if len(sys.argv) > 5 else 15000
    stride = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    jobs = []
    for line in open(path):
        m = re.match(r"(.*) from (\(.*?\)) dist (\d+) T \d+ : (\w+)", line)
        if not m:
            continue
        if want != 'all' and m.group(4) not in want.split(','):
            continue
        jobs.append((m.group(1), m.group(2), int(m.group(3)), m.group(4)))
    jobs = jobs[::stride]
    E = FF.AR.Engine(4, 'seed:134:50', 1450, -100, 40000, L=max(TS) + 600 + 2200 + 4000 + rw,
                     where=os.environ['WHERE'])
    cands = FF.AR.candidates(E, 'Ebar', 600, 2)
    for state, key, dist, was in jobs:
        k0 = eval(key, {'Fraction': Fraction})
        c = next(c for c in cands if c[5] == k0 and c[6] == dist)
        y, n1 = FF.AR.splice(E, c)
        t = 0
        for T in TS:
            y = FF.AR.run_from(y, T - t)
            t = T
            loc = int(E.lo + E.PS[1] / E.PS[0] * T)
            ids = FF.AR.ident(y, n1, E.T0 + T, loc - lw, loc + rw)
            print('%s [%s] T %d |' % (state, was, T), FF.collapse(ids, loc), flush=True)
