"""M1 = 1LA0RA1LB_2RA0RB---  : halting set, attractor N', rank."""
import sys
from harness import *

A, B = 0, 1

def c_inv(cfg):
    q, L, s, R = cfg
    return L.count(2) + (s == 2) + R.count(2) + (q == B)

def pred(cfg):
    """True iff the configuration halts (claimed)."""
    q, L, s, R = cfg
    if c_inv(cfg) <= 1:
        return False
    if q == B:
        return True
    if 2 in L:
        return True
    u = L.count(1)
    z = 0
    for x in (s,) + R:
        if x == 2:
            break
        if x == 0:
            z += 1
    return z <= u

def inN(cfg):
    q, L, s, R = cfg
    return c_inv(cfg) <= 1 or (q == A and s == 0 and not L)

def rank(cfg):
    """Lexicographic rank in N^7, defined outside N'."""
    q, L, s, R = cfg
    rho = R.count(2)
    zeta = 0
    if rho:
        last = max(i for i, x in enumerate(R) if x == 2)
        zeta = R[:last].count(0)
    if q == B:
        if s == 2:
            return (0, 0, 0, 0, 0, 0, 0)
        w = (s,) + R
        j = 0
        while j < len(w) and w[j] == 1:
            j += 1
        # target: nearest 2 strictly left of the head
        if 2 in L:
            t = L.index(2)               # number of cells strictly between target and head
            k = L[:t].count(1)
            g = t + j + 1
        else:
            k = g = 0
        return (rho, zeta, k, g, 0, 3, j)
    # state A
    cells = (s,) + L                      # index 0 = head, 1.. = left cells
    twos = [i for i, x in enumerate(cells) if x == 2]
    if twos:
        r = twos[0]
        W = cells[1:r] if r >= 1 else ()
        if len(twos) >= 2:
            t = twos[1]
            G = cells[r + 1:t]
            k, g = G.count(1), len(G) + 1
        else:
            k = g = 0
    else:
        W = L
        k = g = 0
    onesW = W.count(1)
    ind = 1 if (rho >= 1 and s in (0, 2)) else 0
    if s == 1:
        w = (s,) + R
        j = 0
        while j < len(w) and w[j] == 1:
            j += 1
        phase, counter = 2, j
    elif s == 0:
        e = 0
        while e < len(L) and L[e] == 0:
            e += 1
        phase, counter = 1, e + 1
    else:
        phase, counter = 0, 0
    return (rho, zeta + ind, k, g, onesW, phase, counter)

if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if what in ('set', 'all'):
        lmax = int(sys.argv[2]) if len(sys.argv) > 2 else 9
        check_halting_set('M1', pred, range(1, lmax + 1), cap_non=400000)
    if what in ('rank', 'all'):
        lmax = int(sys.argv[3]) if len(sys.argv) > 3 else 7
        extra = ['B:2' + '1' * k + '[1]' for k in range(1, 6)] + ["A:2" + "1" * k + "[2]" for k in range(1, 6)]
        check_rank('M1', rank, inN, range(1, lmax + 1), extra=extra)
