"""How far a P3 wall forces its left, without periodicity: cells
x in [-K, -1], times [0, D]; col -1 = (011) for all t in [0, D] (phase
rot); Rule 110 at x in [-K+1, -1], t in [0, D-1]; wall col 0 = 1. Prints
the backbone: '#'/'.' forced 1/0, '?' free."""
import sys
from satwall import F
from pysat.solvers import Solver

K, D, rot = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 0
def var(x, t):
    if x == 0: return True
    if x >= 1: return False
    if x == -1: return bool([0, 1, 1][(t + rot) % 3])
    return 1 + (x + K) * (D + 1) + t
cls = []
def rule(l, m, r, y):
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                cl = []; skip = False
                for lit, v in zip((l, m, r), (a, b, c)):
                    if isinstance(lit, bool):
                        if int(lit) != v: skip = True; break
                    else: cl.append(-lit if v else lit)
                if skip: continue
                o = F(a, b, c)
                if isinstance(y, bool):
                    if int(y) == o: continue
                else: cl.append(y if o else -y)
                cls.append(cl)
for x in range(-K + 1, 0):
    for t in range(D):
        rule(var(x - 1, t), var(x, t), var(x + 1, t), var(x, t + 1))
s = Solver(name='cadical195', bootstrap_with=cls)
assert s.solve()
m = set(l for l in s.get_model() if l > 0)
out = []
for t in range(D + 1):
    row = ''
    for x in range(-K, 1):
        v = var(x, t)
        if isinstance(v, bool): row += '#' if v else '.'; continue
        val = v in m
        lit = -v if val else v
        row += ('?' if s.solve(assumptions=[lit]) else ('#' if val else '.'))
    out.append(row)
print('\n'.join(out))
