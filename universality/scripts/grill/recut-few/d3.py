"""Three-symbol designs on the reversed layout (notes: recut-few-symbols.md, 3 on).

Tape   _ GER 0^k _ g unread _      head on the cell left of the separator,
                                   start state L0.
GER is the register reversed: it is swept leftward by L0/L1 (prefix XOR, the
state on leaving at the left blank is the command), and R0/R1 carry the
command back over it unchanged. Consumed cells are written 0 next to it and
are leading zeros of the sweep. `g` is the cell most recently read.

Queue on the tape is Grill Tag's own queue plus one 0 ("T = Q ++ [0]"), not
mu(Q): a 1 is followed by its 0, and command 1 is always a dequeue.
Run n is the commands `1 0^n`.

    python3 d3.py [steps]       # small cases; a trace if a number is given
"""
import sys

from bench import Design, register, grill_steps, spec

REGV = """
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
W 0 -> 0 L W        # return over the queue
W 1 -> 1 L W
W _ -> _ L L0       # separator: start the next sweep
"""

# A9: nine states, 27 entries, complete.
A9_RULES = REGV + """
R0 _ -> _ R E0      # separator, command 0
R1 _ -> 0 R E1      # separator, command 1: the old separator becomes garbage
E0 0 -> 0 L W       # closed: nothing
E0 1 -> 1 R A1      # open: go and append `1 0`
E0 _ -> 0 L W       # (second cell of that append)
A1 0 -> 0 R A1
A1 1 -> 1 R A1
A1 _ -> 1 R E0
E1 0 -> _ R D       # closed: dequeue; g becomes the separator, D looks at the next cell
E1 1 -> _ R R1      # open: dequeue the 0 after the 1, cross as R1 and append 0
E1 _ -> _ L W       # (after R1 wrote the 0 at the end)
D 0 -> 0 L W
D 1 -> 1 L W
D _ -> halt         # the queue is empty
"""

# A8z: eight full states and a ninth with one entry (25 entries). R0 is the
# crosser of command 0; E0 on the blank writes the 0 of the pair and Z the 1.
A8Z_RULES = REGV + """
R0 _ -> _ R E0
R1 _ -> 0 R E1
E0 0 -> 0 L W       # closed: nothing
E0 1 -> 1 R R0      # open: cross as R0
E0 _ -> 0 L Z       # past the end: the 0 of the pair `1 0` ...
Z _ -> 1 L W        # ... and its 1
E1 0 -> _ R D
E1 1 -> _ R R1
E1 _ -> _ L W
D 0 -> 0 L W
D 1 -> 1 L W
D _ -> halt
"""


def commands(runs):
    s = []
    for n in runs:
        s += [1] + [0] * n
    return s


def encodable(runs):
    n = sum(r + 1 for r in runs)
    return n & (n - 1) == 0


def encode(runs, word):
    """Word must be spaced (every 1 followed by a 0)."""
    if not encodable(runs):
        return None
    reg = register(commands(runs))
    tape = ['_'] + [str(c) for c in reversed(reg)] + ['_', '0'] + [str(b) for b in word] + ['0']
    return tape, len(reg)


def read_after(tape, head):
    """Unread queue right of the gate cell under the head (entry (E1, g))."""
    out, i = [], head + 1
    while i < len(tape) and tape[i] != '_':
        out.append(int(tape[i]))
        i += 1
    return tuple(out)


def spaced(word):
    return all(b == 0 or (i + 1 < len(word) and word[i + 1] == 0) for i, b in enumerate(word))


def want(runs, word, limit):
    """What the machine must show at its dequeues. Before a Grill Tag step
    that follows a 0 (gate closed) the unread queue is Q ++ [0]; before the
    step that follows a 1 (gate open, the closing 0 not yet appended) it is
    Q. After the word empties the machine dequeues the lag 0 (unread ()
    after it... shown as (0,) before) and the next dequeue halts.
    Returns (words, halts)."""
    out, prev = [], 0
    for q in grill_steps(runs, word):
        out.append(tuple(q) + (() if prev else (0,)))
        prev = q[0]
        if len(out) >= limit:
            return out, False
    return out + [(0,), ()], True


def make(name, states, rules):
    return Design(name, states, ['_', '0', '1'], rules, 'L0', encode,
                  {('E1', '0'), ('E1', '1')}, read_after)


A9 = make('A9', ['L0', 'L1', 'R0', 'R1', 'E0', 'E1', 'A1', 'D', 'W'], A9_RULES)
A8Z = make('A8Z', ['L0', 'L1', 'R0', 'R1', 'E0', 'E1', 'D', 'W', 'Z'], A8Z_RULES)

SMALL = [([0], []), ([0], [0]), ([0], [1, 0]), ([1], [1, 0]), ([3], [1, 0]), ([1], [1, 0, 1, 0]),
         ([0, 2], [1, 0, 0, 1, 0]), ([1, 1], [0, 1, 0, 1, 0]), ([0, 1, 1, 2], [1, 0, 1, 0, 0, 1, 0, 1, 0, 0]),
         ([7], [0, 1, 0]), ([0, 0, 0, 0], [1, 0] * 4), ([2, 0, 0, 2, 0, 0, 1, 3], [1, 0, 0, 1, 0, 1, 0])]


def check(design, runs, word, limit=120, max_steps=3 * 10 ** 6, want_fn=want):
    assert spaced(word), word
    enc = design.encode(runs, word)
    if enc is None:
        return 'skip', 0, 0
    ref, halts = want_fn(runs, word, limit)
    status, steps, words = design.run(enc[0], enc[1], max_steps, limit + 2)
    ctx = (design.name, runs, word)
    if halts:
        assert status == 'halt', ctx + ('reference halts, machine: ' + status, steps)
        assert words == ref, ctx + ('trace differs', words[:5], ref[:5])
        return 'halt', steps, len(ref)
    assert status in ('steps', 'words'), ctx + ('reference runs on, machine: ' + status,)
    n = min(len(words), len(ref))
    assert n > 0 and words[:n] == ref[:n], ctx + ('trace differs', words[:5], ref[:5])
    return 'run', steps, n


def quick(design, cases=SMALL, **kw):
    ok = 0
    for runs, word in cases:
        try:
            kind, steps, n = check(design, runs, word, 80, 10 ** 6, **kw)
        except AssertionError as e:
            print(f'  FAIL {design.name} {runs} {word}: {e.args[0][3:]}')
            return False
        ok += kind != 'skip'
    m, n = design.cell()
    print(f'  {design.name}: ({m}, {n}), {design.entries()} entries; {ok} small cases agree; '
          f'spec {spec(design)}')
    return True


if __name__ == '__main__':
    quick(A9)
    quick(A8Z)
    if len(sys.argv) > 1:
        tape, head = encode([1, 1], [1, 0])
        A8Z.trace(tape, head, int(sys.argv[1]))
