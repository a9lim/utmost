"""Two (5, 4) tables on the skeleton of section 2 (notes: system-5x4.md, 4).

Neither is a machine for anything universal; they are what the cell holds.

Tape   _ GER 0^k F unread _      queue: `x` is a 1, `0` is a 0; the current
                                 cell F is `_` (a 0, closed) or `x` (a 1, open)

Z18  reading, moving on and the halt, and nothing else: 18 entries. Every
     command 1 moves on, command 0 does nothing; it drains the word.
PF20 the same with the one crosser the cell has room for, R1 itself: all 20
     entries placed, 18 reachable, no halt. An open cell then reads the
     command string the other way round (ones append `0 1`, a zero moves on).

    python3 z54.py
"""
import random

from bench import Design, register, spec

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

SKEL = REG4 + """
L0 x -> x L L0      # return over the queue
R0 _ -> _ L L0      # closed, command 0: nothing
R1 _ -> 0 R Q       # closed, command 1: move on
Q 0 -> _ L L0       # the next cell is a 0: closed
Q x -> x L L0       # the next cell is a 1: open, as it stands
"""

Z18_RULES = SKEL + """
Q _ -> halt         # no next cell
R0 x -> x L L0      # open, command 0: nothing (no crosser to send)
R1 x -> 0 R Q       # open, command 1: move on
"""

PF20_RULES = SKEL + """
Q _ -> x L L0       # second cell of the pair `0 1` (R1 wrote the first)
R1 x -> x R R1      # R1 crosses: open, command 1 appends `0 1`
R0 x -> 0 R Q       # open, command 0: move on
L1 x -> x L L1      # never reached
Q 1 -> halt         # never reached
"""

STATES = ['L0', 'L1', 'R0', 'R1', 'Q']
SYMS = ['_', '0', '1', 'x']


def start(cmds, word):
    reg = register(cmds)
    q = ['_' if word[0] == 0 else 'x'] + ['x' if b else '0' for b in word[1:]]
    return ['_'] + [str(c) for c in reversed(reg)] + ['0'] + q, len(reg) + 1, len(reg)


def queue_of(tape, nreg):
    """(current cell, rest) read off the tape right of the register."""
    i = nreg + 1
    while i < len(tape) and tape[i] == '0':
        i += 1
    if i >= len(tape) or tape[i] == '_' and all(s == '_' for s in tape[i + 1:]) and False:
        return None
    if i >= len(tape):
        return None
    cur = 0 if tape[i] == '_' else 1
    rest = []
    for s in tape[i + 1:]:
        if s == '_':
            break
        rest.append(1 if s == 'x' else 0)
    return cur, rest


def run(design, cmds, word, ncmd, model):
    """Run the table; at every turn of the sweep (one per command) compare the
    queue on the tape with the model's. Returns ('halt'|'run', commands)."""
    tape, head, nreg = start(cmds, word)
    state = 'L0'
    cur, rest = word[0], list(word[1:])
    k = 0
    seen = set()
    for _ in range(10 ** 7):
        if head == len(tape):
            tape.append('_')
        key = (state, tape[head])
        seen.add(key)
        if head == 0 and state in ('L0', 'L1'):
            got = queue_of(tape, nreg)
            assert got == (cur, rest), (design.name, cmds, word, k, got, (cur, rest))
            if k == ncmd:
                return 'run', k, seen
            c = cmds[k % len(cmds)]
            assert c == (state == 'L1')
            nxt = model(c, cur, rest)
            k += 1
            if nxt is None:
                cur = None
            else:
                cur, rest = nxt
        d = design.delta[key]
        if d is None:
            assert cur is None, (design.name, cmds, word, 'halt not expected', k)
            return 'halt', k, seen
        tape[head], head, state = d[0], head + d[1], d[2]
    raise AssertionError('steps')


def drain(c, cur, rest):
    """Z18: command 1 moves on; nothing is ever appended."""
    if c == 0:
        return cur, rest
    return (rest[0], rest[1:]) if rest else None


def parse_flip(c, cur, rest):
    """PF20: a closed cell waits for a 1 and moves on; an open cell appends
    `0 1` at every 1 and moves on at a 0. Moving on from the last cell leaves a 1."""
    if c == cur == 1:
        return cur, rest + [0, 1]
    if c == cur == 0:
        return cur, rest
    return (rest[0], rest[1:]) if rest else (1, [])


Z18 = Design('Z18', STATES, SYMS, Z18_RULES, 'L0', None, set(), None)
PF20 = Design('PF20', STATES, SYMS, PF20_RULES, 'L0', None, set(), None)

if __name__ == '__main__':
    rng = random.Random(54)
    for design, model in ((Z18, drain), (PF20, parse_flip)):
        nh = nr = 0
        seen = set()
        for _ in range(300):
            e = rng.randint(0, 4)
            cmds = [rng.randint(0, 1) for _ in range(2 ** e)]
            word = [rng.randint(0, 1) for _ in range(rng.randint(1, 9))]
            kind, k, s = run(design, cmds, word, 60, model)
            nh += kind == 'halt'
            nr += kind == 'run'
            seen |= s
        m, n = design.cell()
        print(f'{design.name}: ({m}, {n}), {design.entries()} entries, {len(seen)} reached; '
              f'300 systems agree with the model at every command ({nh} halt, {nr} run 60 commands)')
        print('  spec:', spec(design))
        print('  not reached:', sorted(set(design.delta) - seen))
