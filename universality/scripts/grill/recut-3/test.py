"""Test of G38 (three states, eight symbols) against Grill Tag.

    python3 test.py            # about half a minute

Reference: `grill_steps` of ../recut-45/harness.py (the Grill Tag of
lean/Utmost/GrillTag.lean): the queue before every dequeue. The machine is
watched at each of its dequeues (entry `(R1, S)`), where the lower-case
cells right of the gate are its queue. What must hold (notes, section 4):

  machine queue = mu(Q) ++ [0]    at every Grill Tag step it does not skip,

mu dropping the 0 after each 1; the machine skips the step after a 1 (the
cell read there is a 0); and it halts, two dequeues later, exactly when Q
is empty. An entry the table does not define is an error, not a halt, so
the unused entry `(R1, _)` is checked never to be reached.

Programs: only those whose command string (`sum (n_i + 1)`) has length
2^m; a random program is brought to that length by lengthening one run.
"""
import random
import subprocess
import sys
import time

from bench import grill_steps, register
from g38 import G38, commands, encode as encode_prepared

SPEC = '0RB1LA2LA5LA6LA3LA4LA---_7LA1RB2RC5RB6RB5LA4RB6RB_---2RC1RB5RC6RC5RA3RC5RB'


def mu_star(q):
    """Drop the 0 after each 1 (a last 1 has none); add the late 0 unless
    the queue ends in a 1."""
    out, i = [], 0
    while i < len(q):
        out.append(q[i])
        if q[i] == 1 and i + 1 < len(q):
            assert q[i + 1] == 0, ('11 in the queue', q)
            i += 1
        i += 1
    return tuple(out) + (() if q and q[-1] == 1 else (0,))


def encode_direct(runs, word):
    """No Grill Tag steps in the encoder: for words without `11`."""
    reg = register(commands(runs))
    tape = ['_'] + [str(c) for c in reg] + ['S'] + ['st'[b] for b in mu_star(word)] + ['W']
    return tape, 0


def check(runs, word, direct, limit, max_steps):
    ref, halts = [], True
    for q in grill_steps(runs, word):
        ref.append(q)
        if len(ref) >= limit:
            halts = False
            break
    want, k = [], (0 if direct else len(word))
    while True:
        if k >= len(ref):
            if halts:
                want += [(0,), ()]
            break
        want.append(mu_star(ref[k]))
        k += 2 if ref[k][0] else 1
    tape, head = (encode_direct if direct else encode_prepared)(runs, word)
    status, steps, words = G38.run(tape, head, max_steps, len(want) + 2)
    ctx = (runs, word, 'direct' if direct else 'prepared')
    if halts:
        assert status == 'halt', ctx + ('reference halts, machine: ' + status,)
        assert words == want, ctx + ('trace differs', words[:4], want[:4])
        return True, len(want), steps
    assert status in ('steps', 'words'), ctx + ('reference runs on, machine: ' + status,)
    n = min(len(words), len(want))
    assert n >= 5 and words[:n] == want[:n], ctx + ('trace differs', n, words[:4], want[:4])
    return False, n, steps


def random_program(rng, nruns):
    """A program whose command string has length 2^m: draw the runs, then
    lengthen one of them."""
    runs = [rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(nruns)]
    total = sum(r + 1 for r in runs)
    size = 1
    while size < total:
        size *= 2
    runs[rng.randrange(nruns)] += size - total
    return runs


def no_11(rng, n):
    w = []
    for _ in range(n):
        w.append(0 if (w and w[-1]) else rng.randint(0, 1))
    return w


if __name__ == '__main__':
    t0 = time.time()
    out = subprocess.run(['cargo', 'run', '--release', '-q', '--', 'parse', SPEC],
                         capture_output=True, text=True, cwd='../../../..').stdout.strip()
    assert G38.spec() == SPEC and 'states=3 symbols=8' in out and 'has_halt=true' in out, out
    print(out.split('\n')[0])

    edge = [([0], []), ([0], [0]), ([0], [1]), ([0], [1, 1, 1]), ([1], [1]), ([3], [1, 1, 1]),
            ([1, 1], [0, 1, 1]), ([0, 2], [1, 0, 1]), ([0, 1, 1, 2], [1, 1, 0, 1, 1, 0]),
            ([7], [0, 1]), ([0, 0, 0, 0], [1] * 8), ([2, 0, 0, 2, 0, 0, 1, 3], [1, 0, 1, 1]),
            ([0, 0, 1, 0, 0, 0, 0], [1, 1]), ([15], []), ([0] * 16, [1, 0, 1, 0, 1])]
    eh = sum(check(r, w, False, 150, 4 * 10 ** 6)[0] for r, w in edge)
    print(f'{len(edge)} edge cases agree ({eh} halt)')

    rng = random.Random(38)
    for direct, label in ((False, 'any word, encoder runs len(word) Grill Tag steps'),
                          (True, 'words without 11, encoded as they are')):
        nh = nr = deq = 0
        sizes = {}
        for i in range(300):
            runs = random_program(rng, rng.randint(1, 9))
            n = rng.choice([0, 0, 1, 2, 3, 4, 5, 6, 8, 10])
            word = no_11(rng, n) if direct else [rng.randint(0, 1) for _ in range(n)]
            h, d, _ = check(runs, word, direct, 150, 4 * 10 ** 6)
            nh += h
            nr += not h
            deq += d
            size = sum(r + 1 for r in runs)
            sizes[size] = sizes.get(size, 0) + 1
        print(f'300 random systems ({label}): {nh} halt and the machine halts with the same '
              f'queue at every dequeue; {nr} run on for 150 Grill Tag steps and agree; '
              f'{deq} dequeues compared; command lengths {dict(sorted(sizes.items()))}')
    print(f'{time.time() - t0:.0f} s')
