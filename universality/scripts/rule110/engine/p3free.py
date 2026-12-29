"""Time-periodic P3 walls with nothing fixed on the left: which cells are
forced? Constraints only at cells [-K+1, -1] (all neighbours inside)."""
import sys
from satwall import Inst, F
from pysat.solvers import Solver

class Free(Inst):
    def build(self):
        T, K = self.T, self.K
        for x in range(-K + 1, 0):
            for t in range(T):
                self._rule(self.var(x - 1, t), self.var(x, t), self.var(x + 1, t), self.var(x, t + 1))
        return self

T = int(sys.argv[1]); K = int(sys.argv[2])
inst = Free(T, K, [0]*T, [0]*T, p3=True)
# drop the stream columns
del inst.fixed[-K - 2]; del inst.fixed[-K - 1]
inst.build()
with Solver(name='cadical195', bootstrap_with=inst.clauses) as s:
    ok = s.solve(); print('SAT' if ok else 'UNSAT')
    if not ok: sys.exit()
    m = set(l for l in s.get_model() if l > 0)
    g = inst.decode(m)
    # backbone: for each column x, is it forced?
    forced_cols = []
    for x in range(-K, 0):
        free = 0
        for t in range(T):
            v = inst.var(x, t)
            if isinstance(v, bool): continue
            lit = -v if v in m else v
            if s.solve(assumptions=[lit]):
                free += 1
        forced_cols.append((x, free))
    print(forced_cols)
    for t in range(min(T, 24)):
        print(''.join('#' if g[x][t] else '.' for x in range(-K, 1)))
