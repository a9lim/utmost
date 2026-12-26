"""Designs of the skip-tag recut for (4, 5) / (5, 4), one per section of
../../../grill/recut-4-5-skip.md.

    python3 designs.py NAME [trace-steps]

Form toggle: A-form = `0 1`, B-form = `S T`. L toggles the form of every
cell it passes; R0/R1 on B-form are the prefix-XOR register and write A-form.
"""
import sys

from bench import Design, register, mu, prepare, quick, show, skip_check

REGT = """
L 0 -> S L L        # L toggles A -> B (register sweep; also: mark a cell)
L 1 -> T L L
L _ -> _ R R0
R0 S -> 0 R R0      # prefix XOR on B-form, writing A-form
R0 T -> 1 R R1
R1 S -> 1 R R1
R1 T -> 0 R R0
L S -> 0 L L        # L toggles B -> A (return over crossed cells)
L T -> 1 L L
"""

A = {'0': 0, '1': 1}
B = 'ST'


def commands(runs):
    """Run n is `0^n 1`; the stream starts on the 1 that ends the last run."""
    s = []
    for n in runs:
        s += [0] * n + [1]
    return [s[-1]] + s[:-1]


def encodable(runs):
    n = sum(r + 1 for r in runs)
    return n & (n - 1) == 0


def queue_right(tape, i):
    out = []
    while i < len(tape) and tape[i] in A:
        out.append(A[tape[i]])
        i += 1
    return tuple(out)


# ---- T45a: skeleton T as first written (no zeros appended, no halt) -------
T45A_RULES = REGT + """
R0 0 -> S R R0      # cross, A -> B
R0 1 -> T R R0
R1 0 -> S R Q       # command 1 caught on the first garbage cell
R1 1 -> T R Q
Q 0 -> S R Q        # cross
Q 1 -> T R Q
Q T -> S L L        # c = 1 on an open gate: close
Q S -> S R L        # c = 1 on a closed gate: bounce, L marks the head
R0 _ -> _ L L       # closed trip: nothing
Q _ -> 1 L L        # open trip: append a 1
R1 _ -> 1 L L
"""


def t45a_encode(runs, word):
    if not encodable(runs):
        return None
    reg = register(commands(runs))
    tape = ['_'] + [B[c] for c in reg] + ['0', 'S'] + [str(b) for b in word]
    return tape, 0


T45A = Design('T45a', ['L', 'R0', 'R1', 'Q'], ['_', '0', '1', 'S', 'T'], T45A_RULES,
              'L', t45a_encode, {('Q', 'S')}, lambda t, h: queue_right(t, h + 1))


# ---- the walled skeleton: R0 crosses 0 and turns on the first unread 1 ----
# Tape  _ REG 0^k G queue.  Garbage is A-form 0; the gate G is B-form:
# S after a read 0 or a stop (closed), T after a read 1 (open). The queue is
# mu(Q) ++ [0] in A-form.
#   c = 0, closed: R0 passes the gate, crosses zeros, turns on the first 1;
#          if it meets the blank the rest of the queue is zeros: halt.
#   c = 0, open:   the gate hands over to R1, which becomes Q on the next
#          cell; Q crosses and appends a 1.
#   c = 1: R1 becomes Q on the first garbage cell; at a closed gate it
#          bounces (L marks the head); at an open gate it stops.
WALLED = REGT + """
R0 0 -> S R R0      # cross garbage and unread zeros
R0 1 -> 1 L L       # the first unread 1: turn back, nothing done
R0 _ -> halt        # closed, and nothing but zeros left (or the bounce found no cell)
R1 0 -> S R Q       # catch on the garbage; hop on the first unread cell
R1 1 -> T R Q
Q 0 -> S R Q        # cross
Q 1 -> T R Q
Q S -> S R L        # c = 1, closed: bounce; the old gate becomes garbage 0
Q _ -> 1 L L        # append a 1
"""


def walled_encode(runs, word, prep):
    if not encodable(runs):
        return None
    if prep:
        runs, word = prepare(runs, word)
    reg = register(commands(runs))
    q = mu(word) + [0]
    return ['_'] + [B[c] for c in reg] + ['0', 'S'] + [str(b) for b in q], 0


# T45b: (4, 5), 20 entries. Everything but the appended 0: the stop only
# closes the gate. Not a simulation of Grill Tag; the near miss. Without the
# appended 0 the queue can run out behind an open gate, so `(R1,_)`, which
# S55 never reaches, is the append on an empty queue here.
T45B = Design('T45b', ['L', 'R0', 'R1', 'Q'], ['_', '0', '1', 'S', 'T'],
              WALLED + """
Q T -> S L L        # stop: close the gate (no 0 appended)
R1 _ -> 1 L L       # open gate, nothing after it: append a 1
""",
              'L', lambda r, w: walled_encode(r, w, False), {('Q', 'S')},
              lambda t, h: queue_right(t, h + 1))

# S55: (5, 5), 22 entries. T45b with a fifth state C that crosses and
# appends the 0 at a stop. Complete: skip tag on mu(Q) ++ [0].
S55_RULES = WALLED + """
Q T -> 0 R C        # stop: the gate becomes S when L returns; C goes to append a 0
C 0 -> S R C
C 1 -> T R C
C _ -> 0 L L
"""
S55 = Design('S55', ['L', 'R0', 'R1', 'Q', 'C'], ['_', '0', '1', 'S', 'T'], S55_RULES,
             'L', lambda r, w: walled_encode(r, w, True), {('Q', 'S')},
             lambda t, h: queue_right(t, h + 1))
S55_DIRECT = Design('S55', ['L', 'R0', 'R1', 'Q', 'C'], ['_', '0', '1', 'S', 'T'], S55_RULES,
                    'L', lambda r, w: walled_encode(r, w, False), {('Q', 'S')},
                    lambda t, h: queue_right(t, h + 1))

ALL = {'T45a': T45A, 'T45b': T45B, 'S55': S55}

if __name__ == '__main__':
    name = sys.argv[1] if len(sys.argv) > 1 else 'T45a'
    d = ALL[name]
    print(d.name, d.cell(), d.entries(), 'unused', d.unused())
    print('spec', d.spec())
    if len(sys.argv) > 2:
        show(d, [1, 1], [1, 0, 1, 0], int(sys.argv[2]))
