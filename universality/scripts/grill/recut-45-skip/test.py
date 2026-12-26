"""Test of S55 (five states, five symbols, 22 entries) against Grill Tag.

    python3 test.py            # a few seconds

Notes: ../../../grill/recut-4-5-skip.md, section 6. S55 is not in an open
cell ((5, 5) is already universal); it is the complete machine closest to
(4, 5) that this lane reached, and T45b is S55 without its fifth state.

Reference: `grill_steps` of ../recut-45/harness.py, the queue Q before every
Grill Tag dequeue. The machine is watched at each of its dequeues (entry
`(Q, S)`); its queue is the A-form cells right of the gate. What must hold:

  machine queue = mu(Q) ++ [0]   at every Grill Tag step it does not skip
                                 (mu drops the 0 after each 1; the step
                                 after a 1 is skipped and reads a 0);
  the machine halts exactly when Grill Tag does.

The machine may halt before Grill Tag's last dequeues: with the gate closed
and nothing but zeros left, command 0 walks to the blank and halts. So on a
halting system its dequeues must be a prefix of the reference's, and the
cut may only come where every remaining cell is 0.

An entry the table does not define is an error in the bench, not a halt, so
the unused entries `(R1,_)`, `(C,S)`, `(C,T)` are checked never to be reached.

Programs: weight `sum (n_i + 1) = 2^e` (`GrillTag.weight`); a random program
is brought there by lengthening one run. Words: spaced words encoded as they
are (the target `SpacedGrillWitness`), and arbitrary words through an
encoder that first runs Grill Tag for len(word) steps.
"""
import os
import random
import subprocess
import time

# designs first: bench puts ../recut-45 on the path, which has a designs.py too.
from designs import S55, S55_DIRECT, T45B
from bench import grill_steps

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..')

SPEC = '0RB3LA4LA1LA2LA_---3RB2LA1RB2RC_---3RD4RD2RC1RB_2LA3RD4RD3RA1RE_1LA3RE4RE------'


def mu_star(q):
    """Drop the 0 after each 1 (a last 1 has none) and add the late 0."""
    out, i = [], 0
    while i < len(q):
        out.append(q[i])
        if q[i] == 1 and i + 1 < len(q):
            assert q[i + 1] == 0, ('11 in the queue', q)
            i += 1
        i += 1
    return tuple(out) + (() if q and q[-1] == 1 else (0,))


def spaced(w):
    return all(not b or (i + 1 < len(w) and w[i + 1] == 0) for i, b in enumerate(w))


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
    design = S55_DIRECT if direct else S55
    tape, head = design.encode(runs, word)
    status, steps, words = design.run(tape, head, max_steps, len(want) + 2)
    ctx = (runs, word, 'direct' if direct else 'prepared')
    n = min(len(words), len(want))
    assert words[:n] == want[:n], ctx + ('trace differs', words[:4], want[:4])
    if halts:
        assert status == 'halt', ctx + ('reference halts, machine: ' + status,)
        assert len(words) <= len(want), ctx + ('too many dequeues',)
        if len(words) < len(want):          # early halt: only zeros were left
            assert words and not any(words[-1][1:]), ctx + ('early halt with a 1 left', words[-1])
        return True, len(words), steps
    assert status in ('steps', 'words'), ctx + ('reference runs on, machine: ' + status,)
    assert n >= 5, ctx + ('too few dequeues compared', n)
    return False, n, steps


def command_model(runs, cells, stop_appends_zero, limit):
    """The walled skeleton at the level of commands: the queue at each dequeue.

    Run n is `0^n 1`, and the stream starts on the 1 that ends the last run.
    Command 0: gate open, append a 1; gate closed, nothing, or halt if no 1 is
    left. Command 1: gate open, close it (and append a 0 if the table has the
    fifth state); gate closed, dequeue, or halt on an empty queue.
    """
    t, is_open, out, i = list(cells), False, [], len(runs) - 1
    while len(out) < limit:
        if is_open:
            is_open = False
            if stop_appends_zero:
                t.append(0)
        else:
            if not t:
                return out + [()], True
            out.append(tuple(t))
            is_open = t.pop(0) == 1
        i = (i + 1) % len(runs)
        if runs[i]:
            if is_open:
                t += [1] * runs[i]
            elif 1 not in t:
                return out, True
    return out, False


def near_miss(runs, cells, limit, max_steps):
    """T45b against the command model without the appended 0."""
    want, halts = command_model(runs, cells, False, limit)
    tape, head = T45B.encode(runs, [])
    tape = tape[:-1] + [str(b) for b in cells]      # the encoder's queue is the lag cell alone
    status, steps, words = T45B.run(tape, head, max_steps, len(want) + 2)
    n = min(len(words), len(want))
    ctx = (runs, cells)
    assert words[:n] == want[:n], ctx + ('trace differs', words[:4], want[:4])
    if halts:
        assert status == 'halt' and len(words) == len(want), ctx + (status, len(words), len(want))
    else:
        assert status in ('steps', 'words') and n >= 5, ctx + (status, n)
    return halts, n


def random_program(rng, nruns):
    runs = [rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(nruns)]
    total = sum(r + 1 for r in runs)
    size = 1
    while size < total:
        size *= 2
    runs[rng.randrange(nruns)] += size - total
    return runs


def random_spaced(rng, n):
    """A spaced word of about n cells: blocks of zeros and grills."""
    w = []
    while len(w) < n:
        if rng.random() < 0.5:
            w += [0] * rng.randint(1, 3)
        else:
            w += [0] + [1, 0] * rng.randint(0, 3)
    return w


if __name__ == '__main__':
    t0 = time.time()
    out = subprocess.run(['cargo', 'run', '--release', '-q', '--', 'parse', SPEC],
                         capture_output=True, text=True, cwd=ROOT).stdout.strip()
    assert S55.spec() == SPEC, S55.spec()
    assert 'states=5 symbols=5' in out and 'has_halt=true' in out, out
    print(out.split('\n')[0])

    edge = [([0], []), ([0], [0]), ([0], [1, 0]), ([1], [1, 0]), ([3], [1, 0]), ([1, 1], [0, 1, 0]),
            ([0, 2], [1, 0, 1, 0]), ([0, 1, 1, 2], [0, 1, 0, 1, 0, 0, 1, 0]), ([7], [0, 1, 0]),
            ([0, 0, 0, 0], [1, 0] * 8), ([2, 0, 0, 2, 0, 0, 1, 3], [1, 0, 0, 1, 0]),
            ([0, 0, 1, 0, 0, 0, 0], [1, 0, 1, 0]), ([15], []), ([0] * 16, [1, 0, 1, 0, 1, 0]),
            ([31], [1, 0]), ([0, 30], [0, 0, 1, 0])]
    eh = sum(check(r, w, True, 150, 6 * 10 ** 6)[0] for r, w in edge)
    print(f'{len(edge)} edge cases agree ({eh} halt)')

    rng = random.Random(55)
    for direct, label in ((True, 'spaced words, encoded as they are'),
                          (False, 'any word, encoder runs len(word) Grill Tag steps')):
        nh = nr = deq = 0
        sizes = {}
        for i in range(300):
            runs = random_program(rng, rng.randint(1, 9))
            n = rng.choice([0, 0, 1, 2, 3, 4, 5, 6, 8, 10])
            word = random_spaced(rng, n) if direct else [rng.randint(0, 1) for _ in range(n)]
            assert not direct or spaced(word)
            h, d, _ = check(runs, word, direct, 150, 6 * 10 ** 6)
            nh += h
            nr += not h
            deq += d
            size = sum(r + 1 for r in runs)
            sizes[size] = sizes.get(size, 0) + 1
        print(f'300 random systems ({label}): {nh} halt in both; {nr} run on for 150 Grill Tag '
              f'steps and agree; {deq} dequeues compared; weights {dict(sorted(sizes.items()))}')
    out = subprocess.run(['cargo', 'run', '--release', '-q', '--', 'parse', T45B.spec()],
                         capture_output=True, text=True, cwd=ROOT).stdout.strip()
    assert 'states=4 symbols=5' in out and 'has_halt=true' in out, out
    nh = deq = 0
    for i in range(300):
        runs = random_program(rng, rng.randint(1, 9))
        cells = [rng.randint(0, 1) for _ in range(rng.randint(0, 10))]
        h, d = near_miss(runs, cells, 150, 6 * 10 ** 6)
        nh += h
        deq += d
    print(f'near miss T45b {T45B.cell()}, {T45B.entries()} entries: 300 random systems agree with the '
          f'command model that appends no 0 ({nh} halt; {deq} dequeues compared)')
    print(f'{time.time() - t0:.0f} s')
