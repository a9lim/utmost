# integer step-potential certificate for M.reflect with c=-1 (phi(0)=W, phi(1)=0) via LP
import sys, itertools
from scipy.optimize import linprog
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'steppot2'))
import ret, region
m0 = sys.argv[1]; side = sys.argv[2]   # side R: certificate for M.reflect
m = ret.reflect_machine(m0) if side == 'R' else m0
T = region.parse(m)
for b in [2,3,4,5,6,8]:
  for W in [1,2,3,4,5,6,8,10,12,16,20]:
    phi = {0: W, 1: 0} if sys.argv[3] == '-1' else {0: 0, 1: W}
    A=[]; B=[]
    for (q,s),x in T.items():
        if x is None: continue
        w,d,q2 = x
        row=[0]*4
        # bracket R: b*(phi w - phi s) + k q' - b k q ; L: b*(phi w-phi s) + b*b*k q' - b k q   <= -1
        const = b*(phi[w]-phi[s])
        if d > 0: row[q2] += 1
        else: row[q2] += b*b
        row[q] -= b
        A.append(row); B.append(-1-const)
    res = linprog([0]*4, A_ub=A, b_ub=B, bounds=[(-60,60)]*4, integrality=[1]*4, method='highs')
    if res.status == 0:
        k=[int(round(v)) for v in res.x]
        print('b',b,'W',W,'phi',phi,'kappa',k); break
  else: continue
  break
