"""Test of INV (eight states, three symbols) against Grill Tag.

    python3 test.py            # well under two minutes

The machine is run from its table string by the small interpreter below,
not by the `Design` class the design was written in (the two are checked to
be the same table). Reference: `grill_steps` of ../recut-45/harness.py (the
Grill Tag of lean/Utmost/GrillTag.lean): the queue before every step.

What must hold (notes: ../../../grill/recut-few-symbols.md, section 4). The
machine is watched each time it moves on to the next cell, i.e. at the entry
(E1, c) with `c` the current cell. Reading tape `0` as a 1 and tape `1` as a
0, the cells from `c` to the end are

    Q ++ [0]                  if the cell Grill Tag reads is a 0,
    Q ++ [0] ++ (1 0)^n       if it is a 1 and n is the run (the pairs are
                              written, the late 0 is not yet),

at every Grill Tag step, in order; and when Q is empty the machine shows the
one late 0, moves on, and halts at the entry (E0, _). It halts nowhere else,
and no run may reach an undefined entry (there is none: 23 instructions and
the halt fill the table).

Programs: those whose weight `sum (n_i + 1)` is a power of two (a random
program is brought there by lengthening one run). Words: every word, spaced
or not; the empty word included.
"""
import random
import subprocess
import sys
import time

from bench import grill_steps, register, spec
from inv import INV

SPEC = '0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH'
E0, E1 = 4, 5          # states E and F
BLANK = 0              # symbol 0 of the table is the blank; 1 is tape `0`, 2 is tape `1`


def parse(spec_string):
    table = []
    for row in spec_string.split('_'):
        entries = []
        for i in range(0, len(row), 3):
            e = row[i:i + 3]
            entries.append(None if e == '---' else (int(e[0]), -1 if e[1] == 'L' else 1,
                                                    ord(e[2]) - ord('A')))
        table.append(entries)
    return table


TABLE = parse(SPEC)


def commands(runs):
    s = []
    for n in runs:
        s += [0] * n + [1]
    return s


def encode(runs, word):
    """_ GER _ (word ++ [0] inverted); head on the last register cell, state A."""
    reg = register(commands(runs))
    tape = [BLANK] + [1 + c for c in reversed(reg)] + [BLANK] + [2 - b for b in list(word) + [0]]
    return tape, len(reg)


def run(tape, head, max_steps, max_words):
    """Returns (status, steps, words, halt_entry)."""
    tape = list(tape)
    state, steps, words = 0, 0, []
    while steps < max_steps:
        if head == len(tape):
            tape.append(BLANK)
        assert head >= 0, 'left the tape to the left'
        sym = tape[head]
        if state == E1 and sym != BLANK:
            i, out = head, []
            while i < len(tape) and tape[i] != BLANK:
                out.append(2 - tape[i])
                i += 1
            words.append(tuple(out))
            if len(words) > max_words:
                return 'words', steps, words, None
        e = TABLE[state][sym]
        if e is None:
            return 'halt', steps + 1, words, (state, sym)
        tape[head], head, state = e[0], head + e[1], e[2]
        steps += 1
    return 'steps', steps, words, None


def want(runs, word, limit):
    qs = []
    for q in grill_steps(runs, word):
        qs.append(tuple(q))
        if len(qs) > limit:
            break
    halts = len(qs) <= limit
    out = []
    for k, q in enumerate(qs[:limit]):
        out.append(q + (0,) + ((1, 0) * runs[k % len(runs)] if q[0] else ()))
    if halts:
        out.append((0,))
    return out, halts


def check(runs, word, limit, max_steps):
    ref, halts = want(runs, word, limit)
    tape, head = encode(runs, word)
    # a reference still running at `limit` may halt just after it, so the
    # machine is stopped at its `limit`-th move and not allowed to run past
    status, steps, words, entry = run(tape, head, max_steps, len(ref) + 2 if halts else len(ref) - 1)
    ctx = (runs, word)
    if halts:
        assert status == 'halt' and entry == (E0, BLANK), ctx + ('reference halts, machine: ' + status,)
        assert words == ref, ctx + ('trace differs', words[:4], ref[:4])
        return True, len(ref), steps
    assert status in ('steps', 'words'), ctx + ('reference runs on, machine: ' + status, entry)
    n = min(len(words), len(ref))
    assert n >= 5 and words[:n] == ref[:n], ctx + ('trace differs', n, words[:4], ref[:4])
    return False, n, steps


def random_program(rng, nruns):
    runs = [rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(nruns)]
    total = sum(r + 1 for r in runs)
    size = 1
    while size < total:
        size *= 2
    runs[rng.randrange(nruns)] += size - total
    return runs


def spaced_word(rng, n):
    w = []
    while len(w) < n:
        w += [1, 0] if rng.random() < 0.4 else [0]
    return w


if __name__ == '__main__':
    t0 = time.time()
    out = subprocess.run(['cargo', 'run', '--release', '-q', '--', 'parse', SPEC],
                         capture_output=True, text=True, cwd='../../../..').stdout.strip()
    assert spec(INV) == SPEC and 'states=8 symbols=3' in out and 'has_halt=true' in out, out
    assert 'canonical=' + SPEC in out, out
    print(out.split('\n')[0])

    edge = [([0], []), ([0], [0]), ([0], [1, 0]), ([0], [1, 0, 1, 0, 1, 0]), ([1], [1, 0]),
            ([3], [1, 0, 1, 0, 1, 0]), ([1, 1], [0, 1, 0, 1, 0]), ([0, 2], [1, 0, 0, 1, 0]),
            ([0, 1, 1, 2], [1, 0, 1, 0, 0, 1, 0, 1, 0, 0]), ([7], [0, 1, 0]),
            ([0, 0, 0, 0], [1, 0] * 8), ([2, 0, 0, 2, 0, 0, 1, 3], [1, 0, 0, 1, 0, 1, 0]),
            ([0, 0, 1, 0, 0, 0, 0], [1, 0, 1, 0]), ([15], []), ([0] * 16, [1, 0, 0, 1, 0, 0, 1, 0]),
            ([0], [1]), ([0], [1, 1, 1]), ([1, 1], [1, 1, 0, 1])]
    eh = sum(check(r, w, 120, 4 * 10 ** 6)[0] for r, w in edge)
    print(f'{len(edge)} edge cases agree ({eh} halt)')

    rng = random.Random(83)
    for is_spaced, label in ((True, 'spaced words'), (False, 'any word')):
        nh = nr = deq = 0
        sizes = {}
        for i in range(300):
            runs = random_program(rng, rng.randint(1, 9))
            n = rng.choice([0, 0, 1, 2, 3, 4, 5, 6, 8, 10])
            word = spaced_word(rng, n) if is_spaced else [rng.randint(0, 1) for _ in range(n)]
            h, d, _ = check(runs, word, 120, 4 * 10 ** 6)
            nh += h
            nr += not h
            deq += d
            size = sum(r + 1 for r in runs)
            sizes[size] = sizes.get(size, 0) + 1
        print(f'300 random systems ({label}): {nh} halt, and the machine halts at (E0, _) with '
              f'the same queue at every move; {nr} run on for 120 Grill Tag steps and agree; '
              f'{deq} moves compared; weights {dict(sorted(sizes.items()))}')
    # long programs: registers of 64 to 1024 cells
    nh = nr = deq = 0
    sizes = {}
    for nruns in (30, 60, 100, 200, 400, 30, 60, 100):
        runs = random_program(rng, nruns)
        word = spaced_word(rng, 12)
        h, d, _ = check(runs, word, 60, 6 * 10 ** 6)
        nh += h
        nr += not h
        deq += d
        size = sum(r + 1 for r in runs)
        sizes[size] = sizes.get(size, 0) + 1
    print(f'8 long programs: {nh} halt, {nr} run on, all agree; {deq} moves compared; '
          f'weights {dict(sorted(sizes.items()))}')
    print(f'{time.time() - t0:.0f} s')
