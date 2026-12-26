"""Test of D1 (two states, FOURTEEN symbols: the skip-tag form of the
(2, 14)) against Grill Tag, and a prefix check of D6 (thirteen symbols,
no halt entry: a near miss, not a machine).

    python3 test.py            # well under a minute

Reference: `grill_steps` (the Grill Tag of lean/Utmost/GrillTag.lean), the
queue Q before every dequeue. D1 is watched at each of its dequeues (state 1
on the head cell, or on the blank when the word is empty). What must hold:

  machine queue = mu(Q) ++ [0]   at every Grill Tag step it does not skip,

mu dropping the 0 after each 1; the machine skips the step after a 1 (the
cell read there is a 0); and it halts, two dequeues later, exactly when Q is
empty. An entry the table does not define is an error, not a halt.

Programs: weight sum (n_i + 1) = 2^m (one run lengthened to get there).
Words: any word through an encoder that runs len(word) Grill Tag steps, and
spaced words (every 1 followed by a 0) encoded as they are.
"""
import random
import subprocess
import time

from bench import grill_steps, reg2_cells
from d2 import D1, D6, d1_cmds, d1_encode, d6_encode, d6_expected, mu

SPEC = D1.spec()


def encode_direct(runs, word):
    tape = reg2_cells(d1_cmds(runs)) + ['>'] + ['iI'[b] for b in mu(word) + [0]]
    return tape, tape.index('>')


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
        want.append(tuple(mu(list(ref[k])) + [0]))
        k += 2 if ref[k][0] else 1
    tape, head = (encode_direct if direct else d1_encode)(runs, word)
    status, steps, words = D1.run(tape, head, max_steps, len(want) + 2)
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
    runs = [rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(nruns)]
    total = sum(r + 1 for r in runs)
    size = 1
    while size < total:
        size *= 2
    runs[rng.randrange(nruns)] += size - total
    return runs


def spaced(rng, n):
    w = []
    while len(w) < n:
        w += [1, 0] if rng.randint(0, 1) else [0]
    return w


if __name__ == '__main__':
    t0 = time.time()
    out = subprocess.run(['cargo', 'run', '--release', '-q', '--', 'parse', SPEC],
                         capture_output=True, text=True, cwd='../../../..').stdout.strip()
    print('D1', SPEC)
    print(out.split('\n')[0])
    assert 'states=2 symbols=14' in out and 'has_halt=true' in out, out

    edge = [([0], []), ([0], [0]), ([0], [1, 0]), ([1], [1, 0]), ([3], [1, 0, 1, 0]),
            ([1, 1], [0, 1, 0]), ([0, 2], [1, 0, 1, 0]), ([0, 1, 1, 2], [1, 0, 0, 1, 0, 0]),
            ([7], [0, 1, 0]), ([0, 0, 0, 0], [1, 0] * 4), ([2, 0, 0, 2, 0, 0, 1, 3], [1, 0, 1, 0]),
            ([15], []), ([0] * 16, [1, 0, 1, 0, 1, 0])]
    eh = sum(check(r, w, True, 150, 4 * 10 ** 6)[0] for r, w in edge)
    print(f'{len(edge)} edge cases agree ({eh} halt)')

    rng = random.Random(213)
    for direct, label in ((False, 'any word, encoder runs len(word) Grill Tag steps'),
                          (True, 'spaced words, encoded as they are')):
        nh = nr = deq = 0
        sizes = {}
        for i in range(300):
            runs = random_program(rng, rng.randint(1, 9))
            n = rng.choice([0, 0, 1, 2, 3, 4, 5, 6, 8, 10])
            word = spaced(rng, n) if direct else [rng.randint(0, 1) for _ in range(n)]
            h, d, _ = check(runs, word, direct, 150, 4 * 10 ** 6)
            nh += h
            nr += not h
            deq += d
            size = sum(r + 1 for r in runs)
            sizes[size] = sizes.get(size, 0) + 1
        print(f'300 random systems ({label}): {nh} halt and the machine halts with the same '
              f'queue at every dequeue; {nr} run on for 150 Grill Tag steps and agree; '
              f'{deq} dequeues compared; weights {dict(sorted(sizes.items()))}')

    # D6: thirteen symbols, every live entry used, no halt. Prefix of the
    # trace only: it stops before Q empties and before a read 1 that is the
    # last cell, the two corners D6 gets wrong.
    out6 = subprocess.run(['cargo', 'run', '--release', '-q', '--', 'parse', D6.spec()],
                          capture_output=True, text=True, cwd='../../../..').stdout.strip()
    print('D6', D6.spec())
    print(out6.split('\n')[0])
    ok = cut = deq = 0
    for i in range(300):
        runs = random_program(rng, rng.randint(1, 9))
        word = [rng.randint(0, 1) for _ in range(rng.choice([1, 2, 3, 4, 5, 6, 8, 10]))]
        enc = d6_encode(runs, word)
        want = d6_expected(runs, word, 100)
        if enc is None or len(want) < 2:
            cut += 1
            continue
        status, steps, words = D6.run(enc[0], enc[1], 4 * 10 ** 6, len(want) - 1)
        n = min(len(words), len(want))
        assert words[:n] == want[:n] and (n == len(want) or status == 'steps'), (runs, word, status)
        ok += 1
        deq += n
    print(f'D6 (no halt entry): {ok} random systems agree with mu(Q) at every read up to the '
          f'first corner or 100 reads ({deq} reads compared); {cut} skipped as too short')
    print(f'{time.time() - t0:.0f} s')
