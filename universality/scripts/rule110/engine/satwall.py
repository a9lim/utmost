"""SAT search for a stationary engine at Rule 110's right wall.

A stationary engine of period T is a space-time pattern, T-periodic in
every column, with the wall on the right (cell 0 is 1 for ever, cells > 0
are 0) and an outgoing stream on the left. We fix the stream's columns at
cells -K-2 and -K-1 (over one period) and leave the K x T cells
[-K, -1] x Z/T free; the constraints are Rule 110 at every cell of
[-K-1, -1] (cell 0 and the stream's own cells hold automatically). A
model is an exact engine: the whole diagram satisfies the rule, so it is
the evolution of its own t = 0 row.

Options:
  p3        column -1 is (011)^(T/3) (the halt lane's P3 wall class)
  forbid    list of earlier models' cell sets to exclude
"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pysat.solvers import Solver          # noqa: E402


def F(l, c, r):
    return (c & (1 - l)) | (c ^ r)


class Inst:
    def __init__(self, T, K, c0, c1, p3=False, right=None):
        """c0, c1: stream columns at cells -K-2, -K-1 (lists of T bits).
        right: optional dict {cell: column} of further fixed columns
        (e.g. a fixed wall neighbourhood)."""
        self.T, self.K = T, K
        self.clauses = []
        self.unsat = False
        self.fixed = {-K - 2: c0, -K - 1: c1, 0: [1] * T, 1: [0] * T}
        if right:
            self.fixed.update(right)
        if p3:
            assert T % 3 == 0
            self.fixed[-1] = [0, 1, 1] * (T // 3)

    def var(self, x, t):
        t %= self.T
        if x in self.fixed:
            return bool(self.fixed[x][t])
        if x >= 1:
            return False
        return 1 + (x + self.K) * self.T + t

    def build(self):
        T, K = self.T, self.K
        for x in range(-K - 1, 0):
            for t in range(T):
                l, m, r = self.var(x - 1, t), self.var(x, t), self.var(x + 1, t)
                y = self.var(x, t + 1)
                self._rule(l, m, r, y)
                if self.unsat:
                    return self
        return self

    def _rule(self, l, m, r, y):
        ins = [l, m, r]
        for a in (0, 1):
            for b in (0, 1):
                for c in (0, 1):
                    asg = (a, b, c)
                    cl = []
                    sat = False
                    for lit, v in zip(ins, asg):
                        if isinstance(lit, bool):
                            if int(lit) != v:
                                sat = True      # assignment impossible
                                break
                        else:
                            cl.append(-lit if v else lit)
                    if sat:
                        continue
                    out = F(a, b, c)
                    if isinstance(y, bool):
                        if int(y) == out:
                            continue
                    else:
                        cl.append(y if out else -y)
                    if not cl:
                        self.unsat = True
                        return
                    self.clauses.append(cl)

    def solve(self, name='cadical195', assumptions=(), extra=()):
        if self.unsat:
            return None
        with Solver(name=name, bootstrap_with=self.clauses + list(extra)) as s:
            ok = s.solve(assumptions=list(assumptions))
            if not ok:
                return None
            model = set(l for l in s.get_model() if l > 0)
        return self.decode(model)

    def decode(self, model):
        T, K = self.T, self.K
        g = {}
        for x in range(-K - 2, 2):
            g[x] = [int(self.var(x, t)) if isinstance(self.var(x, t), bool)
                    else int(self.var(x, t) in model) for t in range(T)]
        return g


def show(g, T, lo=None, rows=None):
    xs = sorted(g)
    if lo is not None:
        xs = [x for x in xs if x >= lo]
    out = []
    for t in range(rows or T):
        out.append(''.join('#' if g[x][t] else '.' for x in xs))
    return '\n'.join(out)
