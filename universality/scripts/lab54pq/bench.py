#!/usr/bin/env python3
"""Bench for the parity queue at (5, 4) and around it.

Notes: ../../5x4-parity.md.

The system (upstream's Binary13, as in ../binary13/check13.py): commands D
(pop, 1) and A (push, 0) off a cyclic string of power-of-two length. D
removes the first bit and halts on the empty queue; A appends 1 0 1 if the
queue holds an even number of zeros and 0 1 0 1 if odd.

Layout M ("mirrored"): queue on the left, register on the right,

    _  q[n-1] ... q[1] q[0]  x^j  reverse(register)  _

columns _ 0 1 x (digits 0 1 2 3). The prefix-XOR sweep goes left from the
right end in A (carry 0) / B (carry 1) and arrives at the rightmost x as the
command. A command ends when the head stands on the blank right of the
register in the turn state; the queue is read there and compared.

    python3 bench.py            # runs the tables in TABLES
"""
import random
import sys

BL = 0


def parse(spec):
    tab = {}
    for q, row in enumerate(spec.split('_')):
        for a in range(len(row) // 3):
            e = row[3 * a: 3 * a + 3]
            tab[(q, a)] = None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, ord(e[2]) - 65)
    return tab


def enc(n, s):
    if n == 0:
        return list(s)
    h = 2 ** (n - 1)
    a, b = s[:h], s[h:]
    return enc(n - 1, [x ^ y for x, y in zip(a, b)]) + enc(n - 1, b)


def register(c):
    e = len(c).bit_length() - 1
    assert 2 ** e == len(c)
    return enc(e, list(c))


def reference(cmd, q):
    """One command of the parity queue; None for the halt. 1 pops, 0 pushes."""
    if cmd:
        return None if not q else q[1:]
    return q + ([1, 0, 1] if q.count(0) % 2 == 0 else [0, 1, 0, 1])


def random_cmds(rng, d):
    """A cyclic string of 2^d commands made of groups: pops, then one push."""
    n = 1 << d
    while True:
        cmds = []
        while len(cmds) < n:
            cmds += [1] * rng.randint(1, 5) + [0]
        if len(cmds) == n:
            return cmds


def random_queue(rng, words):
    q = []
    for _ in range(words):
        q += [1] if rng.random() < 0.5 else [0, 1]
    return q


# ---- layout M ---------------------------------------------------------------
def build_m(c, q, pad=6):
    reg = register(c)
    tape = [BL] * pad + [1 + b for b in reversed(q)] + [3] + [1 + b for b in reversed(reg)] + [BL]
    return tape, len(tape) - 1          # the blank right of the register


def view_m(tape, right, nreg):
    """The queue at a turn: bits left of the x run, read right to left."""
    i = right - nreg - 1
    assert tape[i] == 3, 'no separator'
    while tape[i] == 3:
        i -= 1
    q = []
    while tape[i] in (1, 2):
        q.append(tape[i] - 1)
        i -= 1
    assert all(v == BL for v in tape[:i + 1]), 'stray cells left of the queue'
    return q


def run_m(spec, c, q, limit, turn=2, cap=2 * 10 ** 6):
    """Compare at every turn. (verdict, entries used)."""
    tab = parse(spec)
    tape, right = build_m(c, q)
    nreg = len(c)
    head, state, used, k = right, turn, set(), 0
    ref, want_halt = list(q), False
    steps = 0
    while steps < cap:
        if head < 1:
            tape.insert(0, BL)
            head += 1
            right += 1
        if head >= len(tape):
            tape.append(BL)
        if head == right and state == turn:
            if want_halt:
                return f'command {k}: no halt after a pop of the empty queue', used
            got = view_m(tape, right, nreg)
            if got != ref:
                return f'command {k}: tape {got} want {ref}', used
            if k >= limit:
                return 'agree, running', used
            nxt = reference(c[k % len(c)], ref)
            k += 1
            if nxt is None:
                want_halt = True
            else:
                want_halt = False
                ref = nxt
        key = (state, tape[head])
        used.add(key)
        e = tab[key]
        if e is None:
            if want_halt:
                return 'agree, halt', used
            return f'halt at command {k}, entry {key}', used
        tape[head], head, state = e[0], head + e[1], e[2]
        steps += 1
    return 'cap', used


def check(spec, trials=2000, seed=54, limit=150, **kw):
    rng = random.Random(seed)
    tally, used = {}, set()
    bad = []
    for _ in range(trials):
        c = random_cmds(rng, rng.randint(1, 5))
        q = random_queue(rng, rng.randint(0, 10))
        verdict, u = run_m(spec, c, q, limit, **kw)
        used |= u
        key = verdict if verdict.startswith('agree') else 'FAIL'
        tally[key] = tally.get(key, 0) + 1
        if key == 'FAIL' and len(bad) < 3:
            bad.append((c, q, verdict))
    return tally, used, bad


# ---- tables -----------------------------------------------------------------
# M64: layout M with six states, A B R P Q Z. 22 instructions and the halt at
# (Z, _). A measure of what layout M costs, not a (5, 4) candidate.
#   A, B   the sweep (inclusive prefix XOR, leftward); A_ and B_ finish the
#          append 1 0 1; Ax = push, Bx = pop
#   R      return to the right blank and turn
#   P, Q   push: cross the x run and the queue leftward counting zeros;
#          P_ appends 1 0 1, Q_ writes 0 and hands to P
#   Z      pop: cross the x run, turn the first bit into x; halt on blank
M64 = ('1LB1LA2LB3LD_'      # A
       '2RC2LB1LA3LF_'      # B
       '0LA1RC2RC3RC_'      # R
       '2LA1LE2LD3LD_'      # P
       '1LD1LD2LE---_'      # Q  (x unused)
       '---3RC3RC3LF')      # Z  (_ = halt)

TABLES = {'M64': (M64, 2)}


def main():
    for name, (spec, turn) in TABLES.items():
        tally, used, bad = check(spec, turn=turn)
        print(f'{name}: {spec}')
        print(f'    {dict(sorted(tally.items()))}; {len(used)} entries read')
        for b in bad:
            print('    FAIL', b)


if __name__ == '__main__':
    main()
