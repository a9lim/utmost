"""P3 forcing lemma, window [t-p, t+m]: bg on columns x, x+1 over the window;
Rule 110 at columns x, x-1, ..., x-d+1 for s in [t-p, t+m-1] (columns
x-1 .. x-d free); is column x-1 at time t forced to bg?  For every column
class mod 9 and time phase mod 3."""
import sys
from satwall import F
from pysat.solvers import Solver
BG = {-9:'111',-8:'100',-7:'101',-6:'111',-5:'010',-4:'110',-3:'111',-2:'001',-1:'011',0:'111'}
def bgc(x, t):
    k = x % 9
    return int(BG[0 if k == 0 else k - 9][t % 3])

def check(x, t, d, p, m):
    L = p + m + 1
    vid = lambda i, s: 1 + (i - 1) * L + (s + p)       # s in [-p, m]
    def val(col, s):
        return bool(bgc(x + col, t + s)) if col >= 0 else vid(-col, s)
    cls = []
    def rule(l, c, r, y):
        for a in (0,1):
            for b in (0,1):
                for cc in (0,1):
                    cl=[]; skip=False
                    for lit, v in zip((l,c,r),(a,b,cc)):
                        if isinstance(lit,bool):
                            if int(lit)!=v: skip=True; break
                        else: cl.append(-lit if v else lit)
                    if skip: continue
                    o=F(a,b,cc)
                    if isinstance(y,bool):
                        if int(y)==o: continue
                    else: cl.append(y if o else -y)
                    cls.append(cl)
    for s in range(-p, m):
        for col in range(0, -d, -1):
            rule(val(col - 1, s), val(col, s), val(col + 1, s), val(col, s + 1))
    target = bgc(x - 1, t)
    lit = vid(1, 0)
    with Solver(name='cadical195', bootstrap_with=cls) as so:
        return not so.solve(assumptions=[-lit if target else lit])

if __name__ == '__main__':
    for p in range(0, 4):
        for d in range(1, 6):
            for m in range(0, 16):
                bad = [(x, t) for x in range(-9, 0) for t in range(3) if not check(x, t, d, p, m)]
                if not bad:
                    print(f'forced: past p={p}, depth d={d}, future m={m}'); break
            else:
                continue
            break
        else:
            print(f'p={p}: not forced for d<=5, m<=15')
