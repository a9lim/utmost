"""The recut designs that were run. Notes: ../../../grill/recut-4-5-states.md.

    python3 designs.py            # test every design
    python3 designs.py S56 800    # one design, 800 random systems

Every design keeps the program in a prefix-XOR register of 0/1 cells left of
the word, swept by three states: L walks left and turns on the blank, R0/R1
carry the running XOR back to the right. The start state is L, with the head
on the blank left of the register, so the first sweep puts out the first
command.
"""
import sys

from harness import Design, register, pow2_at_least, test_design

REG = """
L 0 -> 0 L L
L 1 -> 1 L L
L _ -> _ R R0
R0 0 -> 0 R R0
R0 1 -> 1 R R1
R1 0 -> 1 R R1
R1 1 -> 0 R R0
"""
BIT = {'S': 0, 'T': 1}
SYM = 'ST'


def word_right_of(tape, i):
    """Bits of the S/T cells from position i to the blank."""
    out = []
    while i < len(tape) and tape[i] != '_':
        out.append(BIT[tape[i]])
        i += 1
    return tuple(out)


def tape_of(cmds, middle, word):
    reg = register(cmds)
    return ['_'] + [str(c) for c in reg] + list(middle) + [SYM[b] for b in word], 0


# ---- M46: four states, six symbols, no padding ---------------------------
# Tape  _ PROG garbage M G word.  G is a register cell used as a gate: a
# command 0 leaves it in state G. Command 1 is caught on the pointer M.
# Run n is  1 0^(2n+1):  dequeue raw and invert the rest; then 2n+1 times
# "invert, append a 0 if the gate is 0".
M46_RULES = REG + """
L S -> S L L
L T -> T L L
L M -> M L L
R0 S -> T R R0      # cross the word, inverting
R0 T -> S R R0
R0 _ -> S L L       # append a 0
R0 M -> M R R0
R1 S -> T R R1      # cross the word, inverting, no append
R1 T -> S R R1
R1 _ -> _ L L
R1 M -> S R Q       # the pointer becomes garbage
Q 0 -> M R Q        # the gate becomes the pointer
Q 1 -> M R Q
Q S -> 1 R R1       # head 0: gate 1 (blocked)
Q T -> 0 R R1       # head 1: gate 0 (extending)
Q _ -> halt
"""


def m46_encode(runs, word):
    cmds = []
    for n in runs:
        cmds += [1] + [0] * (2 * n + 1)
    if len(cmds) & (len(cmds) - 1):
        return None                         # no way to pad
    return tape_of(cmds, 'M0', word)


M46 = Design('M46', ['L', 'R0', 'R1', 'Q'], ['_', '0', '1', 'S', 'T', 'M'], M46_RULES,
             'L', m46_encode, {('R1', 'M')}, lambda t, h: word_right_of(t, h + 2),
             note='programs whose command string has length 2^m only')


# ---- M47: four states, seven symbols, every program ----------------------
# Tape  _ PROG M..M G word.  Three forms of the gate, as in the (2, 14):
# 0 extending, N blocked since the dequeue, 1 stopped. The handler (command
# 1, caught on the first M) maps 0 -> 1, N -> 1, and on 1 dequeues.
# Run n is  1 0^(2n+1) 1 0^j:  dequeue, 2n+1 gated appends, stop, pads.
# Every trip past the gate inverts the word, so j is even and the number of
# runs must be even (an odd program is written twice).
M47_RULES = REG + """
L S -> S L L
L T -> T L L
L M -> M L L
L N -> N L L
R0 S -> T R R0
R0 T -> S R R0
R0 _ -> S L L
R0 M -> M R R0
R0 N -> N R R1      # blocked: cross without appending
R1 S -> T R R1
R1 T -> S R R1
R1 _ -> _ L L
R1 M -> M R Q
Q M -> M R Q
Q 0 -> 1 L L        # stop
Q N -> 1 L L        # blocked -> stopped
Q 1 -> M R Q        # stopped: dequeue; the gate joins the garbage
Q S -> N R R1
Q T -> 0 R R1
Q _ -> halt
"""


def m47_encode(runs, word):
    if len(runs) % 2:
        runs = list(runs) * 2
    base = sum(2 * n + 3 for n in runs)
    pad = pow2_at_least(base) - base
    assert pad % 2 == 0
    cmds = []
    for i, n in enumerate(runs):
        j = pad if i == len(runs) - 1 else 0
        cmds += [1] + [0] * (2 * n + 1) + [1] + [0] * j
    return tape_of(cmds, 'M1', word)


M47 = Design('M47', ['L', 'R0', 'R1', 'Q'], ['_', '0', '1', 'S', 'T', 'M', 'N'], M47_RULES,
             'L', m47_encode, {('Q', '1')}, lambda t, h: word_right_of(t, h + 1))


# ---- S56: five states, six symbols, every program ------------------------
# Tape  _ PROG b garbage G word.  b is a phase cell in word symbols: every
# command 0 crosses it and swaps it, and command 1 lands on it. On S the 1
# is the dequeue; on T it does nothing, so 1s after a dequeue are padding.
# Run n is  1 1^j 0^(2n+1).  Gate 0 extending, N blocked (R0 turns back).
S56_RULES = REG + """
L S -> S L L
L T -> T L L
R0 S -> T R R0
R0 T -> S R R0
R0 _ -> S L L
R0 N -> N L L       # blocked: turn back
R1 S -> T R Q       # phase S: dequeue
R1 T -> T L L       # phase T: padding
Q S -> T R Q        # scan the garbage / invert the rest of the word
Q T -> S R Q
Q 0 -> S R C        # the old gate joins the garbage
Q N -> S R C
Q _ -> _ L L
C T -> 0 R Q        # head 1: gate 0, invert the rest
C S -> N L L        # head 0: gate N
C _ -> halt
"""


def s56_encode(runs, word):
    base = sum(2 * n + 2 for n in runs)
    pad = pow2_at_least(base) - base
    cmds = []
    for i, n in enumerate(runs):
        j = pad if i == len(runs) - 1 else 0
        cmds += [1] + [1] * j + [0] * (2 * n + 1)
    return tape_of(cmds, 'S0', word)


def s56_read(tape, head):
    i = head + 1
    while tape[i] in 'ST':
        i += 1
    assert tape[i] in '0N'
    return word_right_of(tape, i + 1)


S56 = Design('S56', ['L', 'R0', 'R1', 'Q', 'C'], ['_', '0', '1', 'S', 'T', 'N'], S56_RULES,
             'L', s56_encode, {('R1', 'S')}, s56_read)


# ---- RV46: four states, six symbols, reversed layout, no padding ---------
# Tape  B GER 0..0 [B] word:  the register is swept leftward by L0/L1 (the
# running XOR goes away from the word), the left end is a B and not the
# blank, and R0/R1 carry the command back over the bits unchanged. Consumed
# cells are 0s, leading zeros of the leftward sweep, so they cost nothing.
# A B before the head is the blocked mark: R0 turns back on it, with no
# inversion. L1 has its blank entry free (the left end is B), so it doubles
# as the crosser that inverts without appending.
# Run n is  1 0^(2n+1), as in M46.
RV46_RULES = """
L0 0 -> 0 L L0
L0 1 -> 1 L L1
L0 B -> B R R0      # left end
L0 S -> S L L0      # return over the word
L0 T -> T L L0
L1 0 -> 1 L L1
L1 1 -> 0 L L0
L1 B -> B R R1      # left end
L1 S -> T R L1      # invert the rest, no append
L1 T -> S R L1
L1 _ -> _ L L0
R0 0 -> 0 R R0
R0 1 -> 1 R R0
R0 S -> T R R0      # cross the word, inverting
R0 T -> S R R0
R0 _ -> S L L0      # append a 0
R0 B -> B L L0      # blocked
R1 0 -> 0 R R1
R1 1 -> 1 R R1
R1 B -> 0 R R1      # the blocked mark joins the garbage
R1 S -> B L L0      # head 0: blocked
R1 T -> 0 R L1      # head 1: invert the rest
R1 _ -> halt
"""


def rv46_encode(runs, word):
    cmds = []
    for n in runs:
        cmds += [1] + [0] * (2 * n + 1)
    if len(cmds) & (len(cmds) - 1):
        return None
    reg = register(cmds)[::-1]              # the sweep runs right to left
    tape = ['B'] + [str(c) for c in reg] + [SYM[b] for b in word]
    return tape, len(reg)                   # head on the last register cell


RV46 = Design('RV46', ['L0', 'L1', 'R0', 'R1'], ['_', '0', '1', 'S', 'T', 'B'], RV46_RULES,
              'L0', rv46_encode, {('R1', 'S'), ('R1', 'T'), ('R1', '_')}, word_right_of,
              note='programs whose command string has length 2^m only')


ALL = {d.name: d for d in (M46, RV46, M47, S56)}

if __name__ == '__main__':
    names = [a for a in sys.argv[1:] if not a.isdigit()] or list(ALL)
    trials = next((int(a) for a in sys.argv[1:] if a.isdigit()), 400)
    for name in names:
        test_design(ALL[name], trials)
