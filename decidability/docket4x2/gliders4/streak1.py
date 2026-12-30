"""Streak of one read prefix, by streak.py's definition (gliders3).  python3 streak1.py t20|t19 P R0"""
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', 'gliders3'))

import sys
from streak import excursion, S0
def streak_of(machine, P, R0):
    L = list(P) + [S0]
    kind, L1, R1 = excursion(machine, list(L), list(R0))
    if kind != 'E': return ('first', kind)
    if len(L) >= 3 and excursion(machine, L[:-2] + [S0], list(R0))[0] != 'S':
        return ('notexact',)
    streak = 0; Lc, Rc = L1, R1; chain=[(L1,R1)]
    while True:
        kind, L2, R2 = excursion(machine, list(Lc), list(Rc))
        if kind != 'E' or streak > 50: break
        streak += 1; Lc, Rc = L2, R2; chain.append((L2,R2))
    return streak, kind, chain
if __name__ == '__main__':
    P=eval(sys.argv[2]); R0=eval(sys.argv[3])
    r=streak_of(sys.argv[1],P,R0)
    print(r[:2])
    if len(r)>2:
        for L,R in r[2]: print('  ',R,[ 'S' if v>=S0 else v for v in L])
