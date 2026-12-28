"""Does Y37 merge runs the way strict Grill Tag does?

Notes: ../../strict-device.md, section 3. Y37 (strict-chase.md section 4):
closed gate, 0: append t, stay; closed, 1: dequeue, the gate opens on a t;
open, 0: halt; open, 1: append s, close. Twins: same program, pointer and
gate, queues of the same length with the same count of t, letters placed
anew. Run both; count pairs that become one queue before either halts.
Strict Grill Tag on cells (t = 1 0, s = 0, SG37's form) is the control.

    python3 y37.py
"""
import random

Y37 = {(False, 0): ('t', True), (False, 1): 'D', (True, 0): 'H', (True, 1): ('s', False)}
SG37 = {(False, 0): 'H', (False, 1): 'D', (True, 0): ('t', True), (True, 1): ('s', False)}


def step(tab, g, q, c):
    act = tab[(g, c)]
    if act == 'H':
        return None
    if act == 'D':
        if not q:
            return None
        return q[0] == 't', q[1:]
    letter, stay = act
    return (g if stay else False), q + letter


def twins(tab, rng, trials=20000):
    merged = split = halted = 0
    for _ in range(trials):
        prog = [rng.choice([0, 0, 1, 1, 1]) for _ in range(rng.choice([8, 16, 32]))]
        n = rng.randint(4, 14)
        a = ''.join(rng.choice('st') for _ in range(n))
        b = ''.join(rng.sample(a, len(a)))
        if a == b:
            continue
        x, y, i = (False, a), (False, b), 0
        for _s in range(3000):
            c = prog[i % len(prog)]
            i += 1
            x, y = step(tab, *x, c), step(tab, *y, c)
            if x is None or y is None:
                halted += 1
                break
            if x == y:
                merged += 1
                break
            if len(x[1]) > 400:
                split += 1
                break
        else:
            split += 1
    return merged, split, halted


if __name__ == '__main__':
    for name, tab in (('Y37', Y37), ('SG37 (strict Grill Tag)', SG37)):
        m, s, h = twins(tab, random.Random(37))
        print(f'{name:24s} merged {m}, still apart {s}, a halt first {h}')
