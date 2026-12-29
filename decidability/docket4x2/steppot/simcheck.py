#!/usr/bin/env python3
"""simcheck.py: run every survey row with a margin at b = 2 on random tapes and check that the
potential, computed from the tape directly (not from the brackets), falls by eps * b^(-+p) at
every step. Guards the survey's conventions (sides, signs, reflection). steppot lane."""
import random, sys
from fractions import Fraction as F
import survey as S

def psi(tape, p, q, side, c, kap, b=F(2)):
    sg = -1 if side == 'L' else 1
    return c * sum(F(v) * b ** (sg * i) for i, v in tape.items()) + kap[q] * b ** (sg * p)

rows = [l.rstrip('\n').split('\t') for l in open('../../data/4x2-steppot-survey.tsv')
        if not l.startswith('#') and not l.startswith('machine')]
random.seed(7)
checked = 0
for r in rows:
    if r[5] in ('-', 'unb'):
        continue
    m, side, c, eps = r[0], r[3], int(r[4]), F(r[5])
    kap = [F(x) for x in r[6].split(',')]
    tm = S.parse(m)
    for trial in range(20):
        tape = {i: random.randrange(2) for i in range(-8, 9)}
        p, q = random.randrange(-4, 5), random.randrange(4)
        for _ in range(300):
            a = tm[q, tape.get(p, 0)]
            if a is None:
                break
            w, d, q2 = a
            before = psi(tape, p, q, side, c, kap)
            weight = F(2) ** ((-p) if side == 'L' else p)
            tape[p] = w; p += d; q = q2
            after = psi(tape, p, q, side, c, kap)
            assert after - before <= -eps * weight, (m, side, c)
            checked += 1
print('steps checked', checked, 'rows', sum(1 for r in rows if r[5] not in ('-', 'unb')))
