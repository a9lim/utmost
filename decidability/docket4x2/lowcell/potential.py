#!/usr/bin/env python3
"""potential.py: the #12 potential Psi = sum_i f(i) 2^-i - kappa(q) 2^-p falls at every step.

Prints, for each non-halting transition of 0LB---_1LC0RD_1LB0LA_1LC1RB, the change of Psi in
units of 2^-p (exact). All seven are negative, the least by 1/20. 4x2-few.md, lowcell lane.
"""
from fractions import Fraction as F
k = {'A': F(1), 'B': F(6, 5), 'C': F(5, 4), 'D': F(1, 2)}
T = {('A', 0): (0, -1, 'B'), ('B', 0): (1, -1, 'C'), ('B', 1): (0, 1, 'D'), ('C', 0): (1, -1, 'B'),
     ('C', 1): (0, -1, 'A'), ('D', 0): (1, -1, 'C'), ('D', 1): (1, 1, 'B')}
for (q, s), (w, d, q2) in T.items():
    delta = (w - s) + k[q] - k[q2] * (F(2) if d == -1 else F(1, 2))
    print(q, s, '->', w, 'LR'[d == 1], q2, delta)
