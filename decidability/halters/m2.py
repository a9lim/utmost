"""M2 = ---0LA1RB_2RB1LA0LB : halting set, attractor N', rank."""
import sys
from harness import *

A, B = 0, 1

def pred(cfg):
    q, L, s, R = cfg
    if q == A:
        if R:
            return True
        for x in (s,) + L:
            if x == 0: return True
            if x == 2: return False
        return True                     # 1^i then blank
    w = (s,) + R
    if 1 in w:
        return True
    if 1 not in L:
        return False
    a = L[:L.index(1)].count(0)
    return w.count(2) > a

def inN(cfg):
    q, L, s, R = cfg
    return q == B and s == 0 and not R

def T_A(x, j):
    """Exact remaining steps for state A, cells x = head, left1, left2, ... and j zeros then a 1 to the right."""
    t = 1
    for i, c in enumerate(x, start=1):
        if c == 0:
            return t
        t += (2 ** (j + i + 1) - 1) if c == 2 else 1
    return t

def rank(cfg):
    q, L, s, R = cfg
    w = R if q == A else (s,) + R
    nu = 0
    marker = None
    for i, x in enumerate(w):
        if x == 1:
            marker = i
            break
        if x == 2:
            nu += 1
    if nu >= 1:
        if q == A:
            i = 0
            x = (s,) + L
            while i < len(x) and x[i] == 1:
                i += 1
            return (nu, 2, i)
        if s == 0:
            j = 0
            while j < len(w) and w[j] == 0:
                j += 1
            return (nu, 1, j)
        i = 0
        while i < len(L) and L[i] == 2:
            i += 1
        return (nu, 0, i)
    # nu == 0
    if q == A:
        x = (s,) + L
        if marker is None:              # right side blank
            i = 0
            while i < len(x) and x[i] == 1:
                i += 1
            return (0, 0, i + 1)
        return (0, 0, T_A(x, marker))
    # state B, nu == 0: w = 0^p 1 ...   (p may be 0)
    p = marker
    assert p is not None
    return (0, 0, p + 1 + T_A((2,) * p + L, 0))

def exact_time_check(lmax):
    """The nu = 0 component is claimed to be the exact number of remaining steps."""
    Tm = parse(MACHINES['M2'])
    bad = n = 0
    for span in range(1, lmax + 1):
        H = [c for c in configs(span) if not inN(c) and rank(c)[0] == 0 and pred(c)]
        res = brute(MACHINES['M2'], H, 10**9)
        for c, r in zip(H, res):
            n += 1
            if rank(c)[2] != r:
                bad += 1
                if bad < 5: print('   T mismatch', fmt(c), rank(c), r)
    print(f'M2 exact-time formula: {n} configs with nu=0 up to span {lmax}, mismatches={bad}')

if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if what in ('set', 'all'):
        lmax = int(sys.argv[2]) if len(sys.argv) > 2 else 9
        check_halting_set('M2', pred, range(1, lmax + 1), cap_non=300000)
    if what in ('rank', 'all'):
        lmax = int(sys.argv[3]) if len(sys.argv) > 3 else 7
        extra = ['B:[2]' + '2' * k + '1' for k in range(1, 9)]
        check_rank('M2', rank, inN, range(1, lmax + 1), extra=extra)
        exact_time_check(lmax)
