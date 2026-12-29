"""Largest length reached over all queues of each length n0 (phase 0),
forward runs to halt or cycle.  Probes whether draining programs have a
bounded excursion (which would make them finite-state, hence decidable)."""
import sys
from sim import parse, step_period

def run(prog, q, n, maxper=20000):
    seen = set(); mx = n
    for t in range(maxper):
        if (q, n) in seen:
            return 'cycle', mx, t
        seen.add((q, n))
        r = step_period(prog, q, n)
        if r is None:
            return 'halt', mx, t
        q, n = r
        mx = max(mx, n)
    return 'unknown', mx, maxper

prog = parse(sys.argv[1]); L = int(sys.argv[2])
for n0 in range(1, L + 1):
    best = (-1, None); halts = 0; tmax = 0; unk = 0
    for q in range(1 << n0):
        f, mx, t = run(prog, q, n0)
        halts += f == 'halt'; unk += f == 'unknown'
        tmax = max(tmax, t)
        if mx - n0 > best[0]:
            best = (mx - n0, q)
    print(n0, 'halt frac %.3f' % (halts / (1 << n0)), 'max excursion', best[0],
          'from', format(best[1], '0%db' % n0)[::-1], 'max periods', tmax, 'unk', unk)
