"""Test of P55 (five states, five symbols; notes: recut-4-5-inv.md, 5) against Grill Tag.

    python3 test.py            # a few seconds

The machine is run from its table string by the interpreter below, not by
the `Design` class (the two are checked to be the same table). Reference:
`grill_steps` (the Grill Tag of lean/Utmost/GrillTag.lean).

Watched: every "move on", the entries (R1, a) and (R1, b). The cells from
the current cell to the end, read a = 0, b = 1, must be Grill Tag's queue
Q at that step if its first cell is a 0, and Q ++ (0 1)^n if it is a 1 (n
the run: the pairs are written, the last 0 of the grill is not yet). When Q
is empty the machine must halt, at (Q, 0), and nowhere else.

Programs: weight sum(n_i + 1) a power of two (a random program is brought
there by lengthening one run). Words: spaced and arbitrary, the empty word
included.
"""
import random
import subprocess
import sys
import time

from bench import grill_steps, register, spec, commands
from p55 import P55

SPEC = '0RC1LA2LB3LA4LA_0RD2LB1LA3RB4RB_0LA1RC2RC3LA4RB_4LE1RD2RD1LA1RE_3LA------3RE4RE'
R1, Q = 3, 4
BLANK, A, B = 0, 3, 4


def parse(s):
    return [[None if row[i:i + 3] == '---' else
             (int(row[i]), -1 if row[i + 1] == 'L' else 1, ord(row[i + 2]) - 65)
             for i in range(0, len(row), 3)] for row in s.split('_')]


TABLE = parse(SPEC)


def encode(runs, word):
    reg = register(commands(runs))
    return [BLANK] + [1 + c for c in reversed(reg)] + [1] + [A + b for b in word], len(reg)


def run(tape, head, max_steps, max_words):
    tape = list(tape)
    state, steps, words = 0, 0, []
    while steps < max_steps:
        if head == len(tape):
            tape.append(BLANK)
        assert head >= 0
        sym = tape[head]
        if state == R1 and sym in (A, B):
            i, out = head, []
            while i < len(tape) and tape[i] in (A, B):
                out.append(tape[i] - A)
                i += 1
            assert all(c == BLANK for c in tape[i:]), 'cells after the queue'
            words.append(tuple(out))
            if len(words) >= max_words:
                return 'words', steps, words, None
        d = TABLE[state][sym]
        if d is None:
            return 'halt', steps + 1, words, (state, sym)
        tape[head], head, state = d[0], head + d[1], d[2]
        steps += 1
    return 'steps', steps, words, None


def reference(runs, word, limit):
    out, k = [], 0
    for q in grill_steps(runs, word):
        if k == limit:
            return out, False
        out.append(tuple(q) if q[0] == 0 else tuple(q) + (0, 1) * runs[k % len(runs)])
        k += 1
    return out, True


def one(runs, word, limit=120):
    ref, halts = reference(runs, word, limit)
    tape, head = encode(runs, word)
    status, steps, words, where = run(tape, head, 5 * 10 ** 6, limit)
    ctx = (runs, word)
    if halts:
        assert status == 'halt' and where == (Q, 1), ctx + (status, where)
        assert words == ref, ctx + (words[:4], ref[:4])
    else:
        assert status == 'words', ctx + (status,)
        assert words == ref[:len(words)] and len(words) == limit, ctx
    return halts, len(words)


def pad(runs, rng):
    w = sum(n + 1 for n in runs)
    p = 1
    while p < w:
        p *= 2
    runs = list(runs)
    runs[rng.randrange(len(runs))] += p - w
    return runs


def spaced_word(rng, cells):
    w = []
    while len(w) < cells:
        w += [1, 0] if rng.random() < 0.4 else [0]
    return w


if __name__ == '__main__':
    t0 = time.time()
    assert spec(P55) == SPEC
    if '--no-cargo' not in sys.argv:
        r = subprocess.run(['cargo', 'run', '--release', '-q', '--', 'parse', SPEC],
                           capture_output=True, text=True, cwd='../../../..')
        print('cargo parse:', (r.stdout or r.stderr).strip().replace('\n', ' | '))
    edge = [([0], []), ([3], []), ([0], [0]), ([0], [1]), ([0], [1, 0]), ([1], [1, 0]), ([3], [1]),
            ([7], [0, 1, 0]), ([1, 1], [1, 1]), ([1, 1], [1, 1, 1]), ([0, 0, 0, 0], [1, 0] * 4),
            ([0, 2], [1, 0, 0, 1, 0]), ([0] * 16, [1, 0, 1, 0, 0]), ([15], [1, 0, 1]),
            ([2, 0, 0, 2, 0, 0, 1, 3], [1, 0, 0, 1, 0, 1, 0])]
    nh = sum(one(r, w)[0] for r, w in edge)
    print(f'{len(edge)} edge cases agree, {nh} halt')
    rng = random.Random(4555)
    for name, gen in (('spaced', spaced_word), ('arbitrary', lambda g, c: [g.randint(0, 1) for _ in range(c)])):
        h = moves = 0
        weights = set()
        for _ in range(300):
            runs = pad([rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(rng.randint(1, 9))], rng)
            weights.add(sum(n + 1 for n in runs))
            hh, n = one(runs, gen(rng, rng.randint(0, 11)))
            h += hh
            moves += n
        print(f'300 random programs on {name} words: {h} halt in both, {300 - h} run on and agree; '
              f'{moves} moves compared; weights {sorted(weights)}')
    for nruns in (30, 100, 400):
        runs = pad([rng.choice([0, 0, 0, 0, 1, 2, 5]) for _ in range(nruns)], rng)
        one(runs, spaced_word(rng, 12), 200)
    print(f'3 long programs (30, 100, 400 runs) agree; {time.time() - t0:.1f} s')
