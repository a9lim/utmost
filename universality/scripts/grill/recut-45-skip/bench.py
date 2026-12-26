"""Bench for the skip-tag recut at (4, 5) and (5, 4).

Notes: ../../../grill/recut-4-5-skip.md.

Reuses ../recut-45/harness.py (Design, the Grill Tag reference, the
prefix-XOR register) and ../recut-3/g38.py (G38, mu, the skip-tag
`expected` trace).

    python3 bench.py            # self-check: G38 on a few cases

A design here is a `Design` whose `read(tape, head)` returns the machine's
queue at its dequeue entry. `skip_check(design, runs, word)` compares that
queue with `mu(Q) ++ [0]` of the Grill Tag reference at every Grill Tag step
the machine does not skip (see g38.expected). `tail` is what the design keeps
after the queue: (0,) for the one-cell lag of G38, () for none.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'recut-45'))
sys.path.insert(0, os.path.join(HERE, '..', 'recut-3'))

from harness import (Design, grill_steps, register, xor_encode, xor_outputs,   # noqa: E402,F401
                     pow2_at_least)
REG = """
L 0 -> 0 L L
L 1 -> 1 L L
L _ -> _ R R0
R0 0 -> 0 R R0
R0 1 -> 1 R R1
R1 0 -> 1 R R1
R1 1 -> 0 R R0
"""

# g38.py does `from bench import Design, REG, register`; when this file is the
# module named `bench`, those names must exist before g38 is imported.
import g38                                                                    # noqa: E402
from g38 import mu, prepare                                                   # noqa: E402,F401


def expected(runs, word, limit, lag=True, prep=True):
    """Queues the machine must show at its dequeues. lag: the queue carries
    one more 0 at the end (G38's `mu(Q) ++ [0]`). prep: the encoder ran
    Grill Tag for len(word) steps first. Returns (words, halts)."""
    if prep:
        runs2, q = prepare(runs, word)
    else:
        runs2, q = list(runs), list(word)
    tail = [0] if lag else []
    out, k = [], 0
    while len(out) < limit:
        if not q:
            return out + ([(0,), ()] if lag else [()]), True
        out.append(tuple(mu(q) + tail))
        b = q.pop(0)
        if b:
            q += [0] + [1, 0] * runs2[k % len(runs2)]
            k += 1
            z = q.pop(0)
            assert z == 0
        k += 1
    return out, False


def skip_check(design, runs, word, limit=80, max_steps=10 ** 6, lag=True, prep=True):
    enc = design.encode(runs, word)
    if enc is None:
        return 'skip', 0, 0
    want, halts = expected(runs, word, limit, lag, prep)
    status, steps, words = design.run(enc[0], enc[1], max_steps, limit + 2)
    ctx = (runs, word)
    if halts:
        assert status == 'halt', ctx + ('reference halts, machine: ' + status, steps)
        assert words == want, ctx + ('trace differs', words[:5], want[:5])
        return 'halt', steps, len(want)
    assert status in ('steps', 'words'), ctx + ('reference runs on, machine: ' + status,)
    n = min(len(words), len(want))
    assert n > 0 and words[:n] == want[:n], ctx + ('trace differs', words[:5], want[:5])
    return 'run', steps, n


def pow2_program(runs, cost=lambda n: n + 1, free=None):
    """Lengthen run `free` (default: the last) so that sum(cost) is 2^m.
    Returns None if the parity cannot be met."""
    runs = list(runs)
    i = len(runs) - 1 if free is None else free
    for extra in range(0, 4096):
        runs2 = runs[:i] + [runs[i] + extra] + runs[i + 1:]
        t = sum(cost(n) for n in runs2)
        if t & (t - 1) == 0:
            return runs2
    return None


SMALL = [([0], []), ([0], [0]), ([0], [1, 0]), ([1], [1, 0]), ([3], [1, 0]),
         ([1, 1], [1, 0, 1, 0]), ([0, 2], [1, 0, 1, 0]), ([1, 1], [0, 1, 0, 1, 0]),
         ([0, 1, 1, 2], [1, 0, 1, 0, 0, 1, 0, 1, 0, 0]), ([2, 0, 3, 1], [1, 0, 1, 0, 1, 0]),
         ([7], [0, 1, 0]), ([0, 0, 1, 0, 0, 0, 0], [1, 0, 1, 0])]


def quick(design, cases=None, limit=80, max_steps=10 ** 6, lag=True, prep=True, verbose=True):
    """Small cases; print the first failure instead of raising."""
    ok = sk = 0
    for runs, word in (cases or SMALL):
        try:
            kind, steps, n = skip_check(design, runs, word, limit, max_steps, lag, prep)
        except AssertionError as e:
            if verbose:
                print(f'  FAIL {design.name} {runs} {word}: {e.args[0][2:]}')
            return False
        ok += kind != 'skip'
        sk += kind == 'skip'
    if verbose:
        m, n = design.cell()
        print(f'  {design.name}: ({m}, {n}), {design.entries()} entries; {ok} small cases agree, '
              f'{sk} skipped; unused {design.unused()}')
    return True


def show(design, runs, word, steps=400, every=None):
    tape, head = design.encode(runs, word)
    design.trace(tape, head, steps, every)


if __name__ == '__main__':
    print('G38 spec:', g38.G38.spec(), g38.G38.entries())
    quick(g38.G38)
    for runs, word in [([1], [1]), ([0, 2], [1, 0, 1])]:
        print(runs, word, g38.check(runs, word, 80, 10 ** 6))
