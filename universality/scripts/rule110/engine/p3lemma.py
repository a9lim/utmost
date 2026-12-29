"""The P3 forcing lemma, checked exhaustively on a finite window.

bg: the time-periodic P3 wall's columns (period-9 background, temporal
period 3), read from the T = 21 SAT model (p3free). Lemma: for every
column x <= -1 of bg and time phase t, if columns x, x+1 agree with bg on
[t, t+m] then every column y = x-1 that satisfies Rule 110 at (x, s) and
(for some left neighbour) at (x-1, s), s in [t, t+m-1], has y(t) = bg(x-1, t).
Induction over columns then gives: a wall in P3 on [t0, t0 + D] forces
bg on column -1-k over [t0, t0 + D - m k]."""
import itertools
from satwall import Inst, F
from pysat.solvers import Solver

T, K = 21, 40
class Free(Inst):
    def build(self):
        for x in range(-self.K + 1, 0):
            for t in range(self.T):
                self._rule(self.var(x-1, t), self.var(x, t), self.var(x+1, t), self.var(x, t+1))
        return self
inst = Free(T, K, [0]*T, [0]*T, p3=True)
del inst.fixed[-K-2]; del inst.fixed[-K-1]
inst.build()
s = Solver(name='cadical195', bootstrap_with=inst.clauses); assert s.solve()
m_ = set(l for l in s.get_model() if l > 0)
g = inst.decode(m_)
bg = {x: g[x] for x in range(-38, 1)}     # trust columns away from the free edge
# bg should be 3-periodic in time and 9-periodic in space
assert all(bg[x][t] == bg[x][t % 3] for x in bg for t in range(T))
assert all(bg[x][t] == bg[x - 9][t] for x in range(-29, 1) for t in range(3))
print('bg columns (t=0,1,2), x = -9..0:', [''.join(map(str, bg[x][:3])) for x in range(-9, 1)])

def forced(b, c, target, t, m):
    """All y on [t, t+m] consistent -> y[0] == target?"""
    for y in itertools.product((0, 1), repeat=m + 1):
        ok = True
        for i in range(m):
            s_ = t + i
            if F(y[i], b[s_ % 3], c[s_ % 3]) != b[(s_ + 1) % 3]:
                ok = False; break
            # exists z with F(z, y[i], b[s]) == y[i+1]
            if not any(F(z, y[i], b[s_ % 3]) == y[i + 1] for z in (0, 1)):
                ok = False; break
        if ok and y[0] != target:
            return False
    return True

for m in range(1, 12):
    good = all(forced(bg[x], bg[x + 1], bg[x - 1][t % 3], t, m)
               for x in range(-9, 0) for t in range(3))
    print('m =', m, 'forces every column pair at every phase:', good)
    if good:
        break
# the base pair (col -1 = P3, col 0 = wall) is bg's (-1, 0) pair:
print('col -1 =', bg[-1][:3], ' col 0 =', bg[0][:3])
