"""Ebar modulators as transducers on gap-class sequences (by hand from the
swap lane's A + Ebar catalog; no simulation).

An Ebar moving left through a stream meets its A's in arrival order.  With
psi = 2 dt - 3 dx (mod 84) of (Ebar - A) (st.kAE), crossing classes and
displacements (phi of the displacement vector):
    psi 66: dA (0,-21) phi 63, dEbar (1,-10) phi 32
    psi 24: dA (0,-7)  phi 21, dEbar (7,-6)  phi 32
    psi 80: dA (0,-7)  phi 21, dEbar (27,-2) phi 60
    psi 10: dA (1,-11) phi 35, dEbar (27,-2) phi 60
    psi 38, 52: absorbed (E2).
Next class: psi' = psi + phi(dEbar) + phi(gap); a gap's class changes by
dA(psi_i) - dA(psi_{i+1}).

python3 -I ebaralg.py           # every zoo stream through 1 or 2 Ebars
"""
import os
import sys
from itertools import product
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from srclib import good_cyclic   # noqa: E402

CROSS = {66: (63, 32), 24: (21, 32), 80: (21, 60), 10: (35, 60)}


def through(ks, psi0, reps=60):
    """Gap classes ks (one period, arrival order) through an Ebar whose
    class with the first A is psi0.  Returns the output period (arrival
    order) once periodic, or None if the Ebar is absorbed."""
    seq = ks * reps
    psis = [psi0]
    for k in seq:
        p = psis[-1]
        if p not in CROSS:
            return None
        psis.append((p + CROSS[p][1] + 10 + 14 * k) % 84)
    if any(p not in CROSS for p in psis[:-1]):
        return None
    out = []
    for i, k in enumerate(seq[:-1]):
        phi = (10 + 14 * k + CROSS[psis[i]][0] - CROSS[psis[i + 1]][0]) % 84
        assert phi % 14 == 10
        out.append((phi - 10) // 14)
    # steady state: the last few periods
    m = len(ks)
    tail = out[-4 * m * 6:]
    for p in range(1, 6 * m + 1):
        if all(tail[t] == tail[t + p] for t in range(len(tail) - p)):
            per = tail[-p:]
            return tuple(per)
    return tuple(tail[-m:])


ZOO = {'E3 (1)': [1], 'K5 (5)': [5], 'T3 (4,4,3)': [4, 4, 3], 'P4 (1,3)': [1, 3],
       'gun (2)': [2], '(3)': [3], '(0)': [0], '(4)': [4]}

if __name__ == '__main__':
    for name, ks in ZOO.items():
        outs = {}
        for psi0 in CROSS:
            o = through(ks, psi0)
            outs[psi0] = o
        print(name, ' '.join('%d:%s%s' % (p, o, '*' if o and good_cyclic(list(o)) else '') for p, o in outs.items()))
    print('two Ebars:')
    for name, ks in ZOO.items():
        found = []
        for p1, p2 in product(CROSS, CROSS):
            o1 = through(ks, p1)
            if not o1:
                continue
            o2 = through(list(o1), p2)
            if o2 and good_cyclic(list(o2)):
                found.append((p1, p2, o1, o2))
        print(name, found[:6])
