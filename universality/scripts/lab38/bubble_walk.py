"""Bubble walk: a way back from the wall to the data front in five entries.

Toggle core (toggle_core.py) with a third marker form q for what B's return
leaves.  The wall cell becomes a bubble u; A meets each body cell with the
bubble on its left and swaps them, so the body moves one cell left and the
bubble ends next to the first y.  Units stay 1, markers come out fresh (p).

    A/1 -> x L A (the count's own entry)   A/u -> 1 R D   D/x -> u R A
    A/q -> x L D                           D/u -> p R D

Test: body of 1/q cells, then y; start in A on the first body cell with u on
its left.  Expect: body (q -> p) moved one cell left, u before the y, A on y.
"""
import random
T = {('A','1'):'xLA', ('A','u'):'1RD', ('D','x'):'uRA', ('A','q'):'xLD', ('D','u'):'pRD'}
random.seed(2)
n = 0
for _ in range(2000):
    body = [random.choice('1q') for _ in range(random.randint(0, 20))]
    tape = ['u'] + body + ['y']
    pos, st, steps = 1, 'A', 0
    while (st, tape[pos]) in T:
        w, d, st = T[(st, tape[pos])]
        tape[pos] = w
        pos += 1 if d == 'R' else -1
        steps += 1
    want = [('p' if c == 'q' else c) for c in body] + ['u', 'y']
    assert tape == want and st == 'A' and pos == len(tape) - 1, (body, tape, st, pos)
    assert steps == 3 * len(body)
    n += 1
print("bodies checked:", n)
