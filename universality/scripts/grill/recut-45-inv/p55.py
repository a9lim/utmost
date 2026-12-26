"""P55: five states, five symbols, the direct design (notes: recut-4-5-inv.md, 5).

Tape   _ GER 0^k c unread _      queue in `a b` (a = 0, b = 1), no separator,
                                 no lag: the tape queue is Grill Tag's queue.
Run n is the commands `0^n 1`. Command 0 on a `b` appends the pair `0 1`,
command 1 moves on and, if c was a `b`, appends the last `0` of the grill
`(0 1)^n 0`. Crossers: L1 (its two free entries; at the far blank the
register's turn steps over it, R1 writes, Q fills the hole) and Q.

    python3 p55.py [steps]
"""
import sys

from bench import Design, register, grill_steps, spec, quick, encodable, commands, SMALL, TINY

REG4 = """
L0 0 -> 0 L L0      # sweep leftward: cell := acc xor cell
L0 1 -> 1 L L1
L1 0 -> 1 L L1
L1 1 -> 0 L L0
L0 _ -> _ R R0      # left end: the command is the state
L1 _ -> _ R R1
R0 0 -> 0 R R0      # carry it back over register and garbage
R0 1 -> 1 R R0
R1 0 -> 0 R R1
R1 1 -> 1 R R1
"""

P55_RULES = REG4 + """
L0 a -> a L L0      # return over the queue, straight into the next sweep
L0 b -> b L L0
R0 a -> a L L0      # command 0, c a 0: nothing
R0 b -> b R L1      # command 0, c a 1: cross as L1 and append `0 1`
R1 a -> 0 L L0      # command 1, c a 0: move on
R1 b -> 0 R Q       # command 1, c a 1: move on, cross as Q and append `0`
L1 a -> a R L1
L1 b -> b R L1      # (L1 _ is the register's turn: leaves the blank, R1 lands past it)
R1 _ -> b L Q       # ... writes the 1 of the pair, and Q fills the hole
Q a -> a R Q
Q b -> b R Q
Q _ -> a L L0       # the 0: of the pair, or the last one of the grill
R0 _ -> _ L L0      # the queue is empty and the command is 0: nothing
Q 0 -> halt         # the queue is empty and the command is 1: R1 wrote past the garbage
"""

SYM = {0: 'a', 1: 'b'}


def encode(runs, word):
    if not encodable_p(runs):
        return None
    reg = register(commands(runs))
    tape = ['_'] + [str(c) for c in reversed(reg)] + ['0'] + [SYM[b] for b in word]
    return tape, len(reg)


def encodable_p(runs):
    n = sum(r + 1 for r in runs)
    return n & (n - 1) == 0


def read_from(tape, head):
    out, i = [], head
    while i < len(tape) and tape[i] in 'ab':
        out.append('ab'.index(tape[i]))
        i += 1
    return tuple(out)


def want(runs, word, limit):
    """At each move (entries (R1,a), (R1,b)) the cells from c on: Grill Tag's
    queue, plus (0 1)^n if c is a 1 (the pairs are there, the last 0 is not)."""
    out, qs = [], []
    for q in grill_steps(runs, word):
        qs.append(tuple(q))
        if len(qs) > limit:
            break
    halts = len(qs) <= limit
    for k, q in enumerate(qs[:limit]):
        out.append(q if q[0] == 0 else q + (0, 1) * runs[k % len(runs)])
    return out, halts


P55 = Design('P55', ['L0', 'L1', 'R0', 'R1', 'Q'], ['_', '0', '1', 'a', 'b'], P55_RULES,
             'L0', encode, {('R1', 'a'), ('R1', 'b')}, read_from)

CASES = [([0], []), ([0], [0]), ([0], [1, 0]), ([1], [1, 0]), ([3], [1, 0]), ([1], [1, 0, 1, 0]),
         ([0, 2], [1, 0, 0, 1, 0]), ([1, 1], [0, 1, 0, 1, 0]), ([1, 1], [1, 1]), ([3], [1]),
         ([0, 1, 1, 2], [1, 0, 1, 0, 0, 1, 0, 1, 0, 0]), ([7], [0, 1, 0]),
         ([0, 0, 0, 0], [1, 0] * 4), ([2, 0, 0, 2, 0, 0, 1, 3], [1, 0, 0, 1, 0, 1, 0])]

if __name__ == '__main__':
    quick(P55, CASES, want_fn=want)
    if len(sys.argv) > 1:
        tape, head = encode([1], [1, 0])
        P55.trace(tape, head, int(sys.argv[1]))
