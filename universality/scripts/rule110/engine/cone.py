"""How far a wall whose column -1 (x_{b-1}) follows a given periodic word
forces its left. Cells x in [-K, -1], times [0, D]; col -1 = pat[(t+rot)%P];
Rule 110 at x in [-K+1, -1], t in [0, D-1]; wall col 0 = 1, col 1 = 0.
Prints UNSAT if no such history, else the backbone ('#'/'.' forced 1/0,
'?' free) with the forced depth per row.  The ether wall W has
x_{b-1} = 1010101 (blocks s s l); s^omega is 10; P3 is 011."""
import sys
from satwall import F
from pysat.solvers import Solver

def run(pat, K, D, rot=0, show=True, cols=None):
    P = len(pat)
    def var(x, t):
        if x == 0: return True
        if x >= 1: return False
        if x == -1: return bool(int(pat[(t + rot) % P]))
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
    if not s.solve():
        if show: print('UNSAT', pat, K, D, rot)
        return None
    m = set(l for l in s.get_model() if l > 0)
    rows = []
    for t in range(D + 1):
        row = ''
        for x in range(-K, 0):
            v = var(x, t)
            if isinstance(v, bool):
                row += '#' if v else '.'; continue
            val = v in m
            forced = not s.solve(assumptions=[-v if val else v])
            row += ('#' if val else '.') if forced else '?'
        rows.append(row)
    if show:
        for t, row in enumerate(rows):
            dep = len(row) - len(row.rstrip('#.')) if '?' in row else len(row)
            k = 0
            for ch in reversed(row):
                if ch == '?': break
                k += 1
            print('%4d %s %3d' % (t, row, k))
    return rows

if __name__ == '__main__':
    pat, K, D = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rot = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    run(pat, K, D, rot)
