"""P3 forcing lemma with depth: given bg on columns x, x+1 over [t, t+m],
and Rule 110 imposed at columns x, x-1, ..., x-d+1 over [t, t+m-1] (the
columns x-1 .. x-d free, x-d's left neighbour free), is col x-1 at time t
forced to bg? Checked by SAT for every column class mod 9 and phase mod 3."""
import sys
from satwall import F
from pysat.solvers import Solver
BG = {-9:'111',-8:'100',-7:'101',-6:'111',-5:'010',-4:'110',-3:'111',-2:'001',-1:'011',0:'111'}
def bgv(x, t):
    return int(BG[-((-x) % 9) if x % 9 else 0][t % 3]) if True else 0
# column class: x mod 9 with x in -9..-1 -> BG[x]; x = 0 -> BG[0] (same as -9)
def bgc(x, t):
    k = x % 9            # 0..8
    key = 0 if k == 0 else k - 9
    return int(BG[key][t % 3])
assert all(bgc(-9, t) == bgc(0, t) for t in range(3))

def check(x, t, d, m):
    # vars: (i, s) for i in 1..d (column x-i), s in 0..m (time t+s)
    vid = lambda i, s: 1 + (i - 1) * (m + 1) + s
    def val(col, s):          # col offset: 0 -> x, 1 -> x+1, -i -> x-i
        if col >= 0:
            return bool(bgc(x + col, t + s))
        return vid(-col, s)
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
                    if not cl: return False
                    cls.append(cl)
        return True
    for s in range(m):
        for col in range(0, -d, -1):      # columns x, x-1, ..., x-d+1
            if not rule(val(col - 1, s), val(col, s), val(col + 1, s), val(col, s + 1)):
                return True   # contradiction already: vacuous
    target = bgc(x - 1, t)
    lit = vid(1, 0)
    with Solver(name='cadical195', bootstrap_with=cls) as so:
        return not so.solve(assumptions=[-lit if target else lit])

for d in range(1, 8):
    for m in range(1, 25):
        if all(check(x, t, d, m) for x in range(-9, 0) for t in range(3)):
            print('forced with depth', d, 'window', m); break
    else:
        print('depth', d, ': not forced up to window 24')
        continue
    break

print([ (x,t,check(x,t,2,6)) for x in range(-9,0) for t in range(3)])
print([bgc(x,0) for x in range(-12,1)])
