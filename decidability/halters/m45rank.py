"""Rank functions for M4 and M5 (regular halting sets): exact inside the current counter phase,
geometric upper bound for the phases still to come.  Tested on every halting configuration."""
import sys
sys.setrecursionlimit(100000)
from harness import *
from m45 import pred4, pred5
A, B = 0, 1

def make_rank(name, pivot, halt_sym, over):
    """pivot: the symbol A bounces on (1 for M4, 2 for M5); halt_sym: the symbol A halts on;
    over: fixed cost of the overflow round beyond 2*i0 (3 for M4, 5 for M5)."""
    Tm = parse(MACHINES[name])
    def K(R):
        i0 = len(R)
        for i, c in enumerate(R):
            if c == 0:
                i0 = i; break
        return sum(2 ** (i + 2) - 2 for i in range(i0) if R[i] == 1) + 2 * i0 + over
    def G(m, x):
        acc = 0
        for c in x:
            if c == halt_sym:
                return acc + 1
            if c == 0:
                acc += 1; m += 1
            else:                       # a future pivot
                acc += 4 * 2 ** m + (over - 3); m += 2
        raise ValueError('no halting cell on the left')
    def phi(cfg):
        q, L, s, R = cfg
        if q == A and s == halt_sym:
            return 1
        if q == A and s == pivot:
            return K(R) + G(len(R) + 2, L)
        return 1 + phi(step(Tm, cfg))
    return phi

rank4 = make_rank('M4', 1, 2, 3)
rank5 = make_rank('M5', 2, 1, 5)

if __name__ == '__main__':
    lmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    ok4 = check_rank('M4', rank4, lambda c: not pred4(c), range(1, lmax + 1),
                     extra=['A:2' + '1' * k + '[1]' for k in range(1, 9)])
    ok5 = check_rank('M5', rank5, lambda c: not pred5(c), range(1, lmax + 1),
                     extra=['A:1' + '2' * k + '[2]' for k in range(1, 9)])
    # growth: rank of the slowest family against its true halting time
    for name, rk, tpl in (('M4', rank4, 'A:2{}[1]'), ('M5', rank5, 'A:1{}[2]')):
        sym = '1' if name == 'M4' else '2'
        cs = [cfg_of(tpl.format(sym * k)) for k in range(1, 9)]
        ts = brute(MACHINES[name], cs, 10**9)
        print(name, 'rank vs true steps on the slowest family:', [(rk(c), t) for c, t in zip(cs, ts)])
