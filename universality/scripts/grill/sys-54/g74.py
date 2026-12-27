"""G74: Grill Tag on four symbols, seven states, 24 entries (notes: system-5x4.md, 3).

Not a candidate for (5, 4); it is the measure of what this architecture costs
on the symbols `_ 0 1 x`.

Tape   _ GER 0^k F unread _        start L0 on the last garbage cell
Queue in skip coding: `x` is the pair `1 0`, `0` is a 0. The current cell F
is `_` when it is a 0 (closed) and stays `x` when it is a pair (open).
Run n is the commands `0^n 1`. The grill is appended in Grill Tag's own
order: its leading 0 when the pair becomes current (Q hands to D), then one
`x` for each command 0 (C); command 1 turns the open `x` into `_`, the 0 of
the pair, which the next run reads.

    python3 g74.py [steps]
"""
import random
import sys

from bench import Design, register, grill_steps, spec, compare, commands, spaced

REG4 = """
L0 0 -> 0 L L0
L0 1 -> 1 L L1
L1 0 -> 1 L L1
L1 1 -> 0 L L0
L0 _ -> _ R R0
L1 _ -> _ R R1
R0 0 -> 0 R R0
R0 1 -> 1 R R0
R1 0 -> 0 R R1
R1 1 -> 1 R R1
"""

G74_RULES = REG4 + """
L0 x -> x L L0      # return over the queue, straight into the sweep
R0 _ -> _ L L0      # closed, command 0: nothing
R1 _ -> 0 R Q       # closed, command 1: move on
Q 0 -> _ L L0       # the next cell is a 0: closed
Q x -> x R D        # the next cell is a pair: open, and D appends the grill's 0
Q _ -> halt         # no next cell
R0 x -> x R C       # open, command 0: append a pair
R1 x -> _ L L0      # open, command 1: the 0 of the pair is now the current cell
C 0 -> 0 R C
C x -> x R C
C _ -> x L L0
D 0 -> 0 R D
D x -> x R D
D _ -> 0 L L0
"""


def skip(word):
    out, i = [], 0
    while i < len(word):
        if word[i]:
            assert i + 1 < len(word) and word[i + 1] == 0, 'word not spaced'
            out.append('x')
            i += 2
        else:
            out.append('0')
            i += 1
    return out


def encode(runs, word):
    n = sum(r + 1 for r in runs)
    if n & (n - 1):
        return None
    reg = register(commands(runs))
    cells = skip(word)
    if not cells:
        q = ['_']                       # a closed cell that nothing follows: one run, then the halt
    elif cells[0] == '0':
        q = ['_'] + cells[1:]
    else:
        q = cells + ['0']               # the pair is current and its grill's 0 is already there
    tape = ['_'] + [str(c) for c in reversed(reg)] + ['0'] + q
    return tape, len(reg) + 1


def read_from(tape, head):
    out, i = [], head
    while i < len(tape):
        s = tape[i]
        if s == 'x':
            out += [1, 0]
        elif s == '0' or (s == '_' and i == head):
            out.append(0)
        else:
            break
        i += 1
    return tuple(out)


def want(runs, word, limit):
    """Watched at the command 1 of every run. Grill Tag reads a 0: the tape is
    its word. It reads a 1: the tape is its word with this run's grill."""
    out, qs = [], []
    for q in grill_steps(runs, word):
        qs.append(tuple(q))
        if len(qs) > limit:
            break
    halts = len(qs) <= limit
    for k, q in enumerate(qs[:limit]):
        out.append(q if q[0] == 0 else q + (0,) + (1, 0) * runs[k % len(runs)])
    if not word:
        out = [(0,)]
    return out, halts


G74 = Design('G74', ['L0', 'L1', 'R0', 'R1', 'Q', 'C', 'D'], ['_', '0', '1', 'x'], G74_RULES,
             'L0', encode, {('R1', '_'), ('R1', 'x')}, read_from)


def check(runs, word, limit=120):
    enc = G74.encode(runs, word)
    if enc is None:
        return None
    ref, halts = want(runs, word, limit)
    return compare(G74, ref, halts, enc[0], enc[1], limit, ctx=('G74', runs, word))


def rand_spaced(rng, n):
    w = []
    while len(w) < n:
        w += [1, 0] if rng.random() < 0.4 else [0]
    return w


if __name__ == '__main__':
    print('spec:', spec(G74), ' entries:', G74.entries(), 'of', 28)
    rng = random.Random(54)
    nh = nr = moves = 0
    cases = [([0], []), ([0], [0]), ([0], [1, 0]), ([1], [1, 0]), ([3], [1, 0]), ([7], [0, 1, 0]),
             ([1, 1], [0, 1, 0, 1, 0]), ([0, 2], [1, 0, 0, 1, 0]), ([0, 0, 0, 0], [1, 0] * 4)]
    while len(cases) < 400:
        runs = [rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(rng.randint(1, 9))]
        w = sum(r + 1 for r in runs)
        if w & (w - 1):
            continue
        cases.append((runs, rand_spaced(rng, rng.randint(0, 11))))
    for runs, word in cases:
        kind, steps, n = check(runs, word)
        nh += kind == 'halt'
        nr += kind == 'run'
        moves += n
    print(f'{len(cases)} systems: {nh} halt in both, {nr} run on and agree; {moves} runs compared')
    if len(sys.argv) > 1:
        tape, head = encode([1, 1], [1, 0, 0])
        G74.trace(tape, head, int(sys.argv[1]))
