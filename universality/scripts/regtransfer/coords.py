#!/usr/bin/env python3
"""Coordinate facts about the integrate-then-difference register and the
parity queue. Notes: ../../register-transfer.md, section 1.

    python3 coords.py        # all checks, a second or two

S(l) is the suffix XOR (S(l)_j = l_j ^ ... ^ l_(n-1)), T(l) the prefix XOR
(front first). Lists are front first.
"""
import random


def S(l):
    out, p = [], 0
    for b in reversed(l):
        p ^= b
        out.append(p)
    return out[::-1]


def T(l):
    out, p = [], 0
    for b in l:
        p ^= b
        out.append(p)
    return out


def par(l):
    return sum(l) % 2


# PQ54's system on its tape bits z (idq2.tokens on PQ54):
#   P: z <- (z ++ tok(par z))[1:],  tok(0) = 010, tok(1) = 1010;  D: z <- z[1:]
PQ_TOK = {0: [0, 1, 0], 1: [1, 0, 1, 0]}


def pq54_P(z):
    return (z + PQ_TOK[par(z)])[1:]


def check_inverting_tag(rng, trials=20000):
    """In q = S(z): P pops q_0, and appends S(010) = 110 after complementing
    the rest when q_0 = 0, or S(1010) = 0110 when q_0 = 1. D is a pop."""
    for _ in range(trials):
        z = [rng.randint(0, 1) for _ in range(rng.randint(1, 14))]
        q = S(z)
        got = S(pq54_P(z))
        if q[0] == 0:
            want = [1 - b for b in q[1:]] + [1, 1, 0]
        else:
            want = q[1:] + [0, 1, 1, 0]
        assert got == want, (z, got, want)
        assert S(z[1:]) == q[1:]
    return trials


# Upstream's parity queue on plain bits c: push appends 101 on an even
# number of zeros, 0101 on an odd number; pop drops the front.
def up_push(c):
    zeros = (len(c) - sum(c)) % 2
    return c + ([0, 1, 0, 1] if zeros else [1, 0, 1])


def check_front_and_length(rng, trials=20000):
    """In q = S(c): push appends 011 if q_0 ^ (n mod 2) = 0 and 0011 if 1
    (q_0 taken as 0 on the empty queue), and leaves the rest alone; pop is
    a pop. So the fused P = push, pop reads and drops the front bit."""
    for _ in range(trials):
        c = [rng.randint(0, 1) for _ in range(rng.randint(0, 14))]
        q = S(c)
        f = q[0] if q else 0
        want = q + ([0, 1, 1] if (f ^ (len(c) % 2)) == 0 else [0, 0, 1, 1])
        assert S(up_push(c)) == want, (c, S(up_push(c)), want)
        if c:
            assert S(c[1:]) == q[1:]
            fused = S(up_push(c)[1:])
            assert fused == want[1:]
    return trials


def check_dropped_is_next(rng, trials=2000):
    """The register r -> (r_1, ..., r_(N-1), parity r): the dropped cell
    r_0 of round t is the command parity(r) of round t + 1."""
    for _ in range(trials):
        r = [rng.randint(0, 1) for _ in range(rng.randint(1, 12))]
        for _ in range(30):
            nxt = r[1:] + [par(r)]
            assert par(nxt) == r[0]
            r = nxt
    return trials


def check_pop_T(rng, trials=20000):
    """IPQ44: T and a pop commute up to a complement by the popped bit."""
    for _ in range(trials):
        q = [rng.randint(0, 1) for _ in range(rng.randint(1, 14))]
        assert T(q)[1:] == [b ^ q[0] for b in T(q[1:])]
    return trials


def round_trip_away(cells):
    """One round of the cyclic register in FOLD's orientation, cells listed
    from the separator outward: integrate going away from the separator
    (parity 0 at the start), turn into the differentiator with previous
    value 0, differentiate back. Returns (new cells, state at the separator)."""
    y, p = [], 0
    for b in cells:
        p ^= b
        y.append(p)
    out, prev = [0] * len(cells), 0
    for j in reversed(range(len(cells))):
        out[j] = y[j] ^ prev
        prev = y[j]
    return out, prev


def check_popped_zeros(rng, trials=2000):
    """FH73 keeps popped zeros between the register and the separator.
    Under the cyclic register they are cells of the register: each one is
    delivered to the separator as a command 0 before the program resumes."""
    for _ in range(trials):
        r = [rng.randint(0, 1) for _ in range(rng.randint(1, 10))]
        k = rng.randint(1, 5)
        cells, cmds = [0] * k + r, []
        for _ in range(k + len(r)):
            cells, c = round_trip_away(cells)
            cmds.append(c)
        assert cmds == [0] * k + r, (r, k, cmds)
    return trials


def check_pascal(nmax=40, kmax=70):
    """T^k of the all-ones word is row k of Pascal's triangle mod 2:
    T^k(1^n)_i = C(i + k, k) mod 2."""
    from math import comb
    for n in range(1, nmax):
        v = [1] * n
        for k in range(kmax):
            assert v == [comb(i + k, k) % 2 for i in range(n)], (n, k)
            v = T(v)
    return (nmax - 1) * kmax


def main():
    rng = random.Random(28)
    print('T^k(1^n) = Pascal mod 2:', check_pascal(), 'cases')
    print('popped zeros become commands 0:', check_popped_zeros(rng), 'registers')
    print('inverting tag form of PQ54:', check_inverting_tag(rng), 'queues')
    print('front-and-length form of the parity queue:', check_front_and_length(rng), 'queues')
    print('dropped cell = next command:', check_dropped_is_next(rng), 'registers x 30 rounds')
    print('pop . T = complement^q0 . T . pop:', check_pop_T(rng), 'queues')


if __name__ == '__main__':
    main()
