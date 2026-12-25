"""M1 phase II: number of frontier 0-reads (macro steps) until halt, against the 3-register recursion
   x = d + 6;  cell 0 of G: N += 1, x += 2;   cell 1 of G: N += x - 2, x *= 2;   end: N += 1.
Configuration: target 2, G (read from the runner outwards), runner 2, 0^d, head on a blank frontier cell, state A."""
import itertools
from harness import *
Tm = parse(MACHINES['M1'])
def N_formula(d, G):
    x, N = d + 6, 0
    for g in G:
        if g == 0: N += 1; x += 2
        else: N += x - 2; x *= 2
    return N + 1
def N_sim(d, G):
    # left word nearest-first: 0^d, runner, G (nearest the runner first), target
    c = (0, (0,) * d + (2,) + tuple(G) + (2,), 0, ())
    n = 0
    while True:
        q, L, s, R = c
        if q == 0 and s == 0 and not R:
            n += 1                      # a frontier read: A on a 0 with nothing to its right
        c2 = step(Tm, c)
        if c2 is None:
            return n
        c = c2
bad = tot = 0
for m in range(0, 7):
    for G in itertools.product((0, 1), repeat=m):
        for d in range(0, 4):
            tot += 1
            if N_formula(d, G) != N_sim(d, G):
                bad += 1
                if bad < 5: print('mismatch', d, G, N_formula(d, G), N_sim(d, G))
print(f'M1 macro-step count formula: {tot} cases (|G|<=6, d<=3), mismatches={bad}')
# size of the rank components along the slowest runs
from m1 import rank, inN
for k in range(1, 7):
    c = cfg_of('B:2' + '1' * k + '[1]')
    mx = [0] * 7; n = 0
    while c is not None and not inN(c):
        r = rank(c); mx = [max(a, b) for a, b in zip(mx, r)]
        c = step(Tm, c); n += 1
    print(f'B:2 1^{k} [1]: steps={n} max of each rank component={mx}')
