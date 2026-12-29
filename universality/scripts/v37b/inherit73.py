"""Section 6 of v37b-medium.md: the finite-carry test for the four (7, 3)
systems of 7x3-variants.md section 1 (N0, M1, N1, M0).

A bit read at run k emits a word fixed by (bit, k); the phase of a bit is its
place in the stream mod P.  The emission of bit n starts at
|w| + sum of earlier emission lengths, and the lengths are 2k or 2k - 1
(N1, M0) or k + 1 or k (N0, M1).  With P | sigma the start mod P follows from
the parent's place mod P and its count of non-markers so far mod P, so the
state (place mod P, non-markers before it mod P, bit) should determine the
states of the children.  `check` counts conflicts as inherit.py does.

    python3 inherit73.py NAME RUNS [runs]
"""
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '7x3var'))
from systems import emit, HALT  # noqa: E402


def stream(name, runs, bits, ptr, nmax):
    P = len(runs)
    s = list(bits)
    par = [None] * len(bits)   # parent index of each bit (None for the start)
    n = 0
    while n < nmax and n < len(s):
        k = runs[(ptr + n) % P]
        e = emit(name, s[n], k)
        if e == HALT:
            return s, par, n, 'halt'
        for x in e:
            s.append(x)
            par.append(n)
        n += 1
    return s, par, n, 'ok' if n >= nmax else 'empty'


def check(name, runs, nruns=30, nmax=40000, seed=1):
    rng = random.Random(seed)
    P = len(runs)
    marker = 1 if name in ('N0', 'N1') else 0
    table, conflicts, pairs = {}, 0, 0
    for _ in range(nruns):
        bits = [rng.randint(0, 1) for _ in range(rng.randint(2, 12))]
        ptr = rng.randrange(P)
        s, par, n, end = stream(name, runs, bits, ptr, nmax)
        nm = [0]
        for x in s:
            nm.append(nm[-1] + (x != marker))
        const = (len(bits), nm[len(bits)], ptr)

        def st(i):
            return ((ptr + i) % P, nm[i] % P, s[i])
        kids = {}
        for i in range(len(bits), len(s)):
            kids.setdefault(par[i], []).append(i)
        for p, ch in kids.items():
            if p is None or p < len(bits) or not ch or ch[-1] >= n:
                continue
            key = (const, st(p))
            val = tuple(st(i) for i in ch)
            pairs += 1
            if key in table:
                conflicts += table[key] != val
            else:
                table[key] = val
    return pairs, conflicts, len(table)


if __name__ == '__main__':
    name = sys.argv[1]
    runs = [int(c) for c in sys.argv[2].split(',')]
    nr = int(sys.argv[3]) if len(sys.argv) > 3 else 30
    print(name, runs, 'P | sigma' if sum(runs) % len(runs) == 0 else 'P does not divide sigma',
          '(parents, conflicts, states):', check(name, runs, nr))
