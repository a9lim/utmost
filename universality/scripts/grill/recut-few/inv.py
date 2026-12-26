"""INV: eight states, three symbols (notes: recut-few-symbols.md, section 4).

Reversed layout as in d3.py, but the queue is written with the bits inverted:
tape 0 is a Grill Tag 1, tape 1 is a Grill Tag 0. Tape

    _ GER 0^k _ c unread _        start state L0, head left of the separator

`c` is the current cell: the one Grill Tag reads in this run. Run n is the
commands `0^n 1`: each 0 appends a pair if c is a 1, the 1 moves on to the
next cell (and appends the late 0 if c was a 1).

    python3 inv.py [steps]
"""
import sys

from bench import Design, register, grill_steps, spec
from d3 import REGV, encodable, spaced

INV_RULES = REGV + """
R0 _ -> _ R E0      # separator, command 0
R1 _ -> 0 R E1      # separator, command 1: it becomes garbage. At the end of the
                    #   queue: the first cell of a pair (tape 0 = a 1)
E0 1 -> 1 L W       # c is a 0: nothing
E0 0 -> 0 R R1      # c is a 1: cross as R1 and append the pair `1 0` (tape `0 1`)
E0 _ -> halt        # reached only after a move that found no cell
E1 1 -> _ R W       # c is a 0: move on; c becomes the separator, W looks at the next cell
E1 0 -> _ R A       # c is a 1: move on, and append the late 0
E1 _ -> 1 L W       # second cell of the pair
A 0 -> 0 R A
A 1 -> 1 R A
A _ -> 1 L W        # the late 0 (tape 1)
"""


def commands(runs):
    s = []
    for n in runs:
        s += [0] * n + [1]
    return s


def encode(runs, word):
    if not encodable(runs):
        return None
    reg = register(commands(runs))
    cells = [1 - b for b in list(word) + [0]]
    tape = ['_'] + [str(c) for c in reversed(reg)] + ['_'] + [str(c) for c in cells]
    return tape, len(reg)


def read_from(tape, head):
    """Grill Tag bits from the current cell (under the head) to the end."""
    out, i = [], head
    while i < len(tape) and tape[i] != '_':
        out.append(1 - int(tape[i]))
        i += 1
    return tuple(out)


def want(runs, word, limit):
    """At each move (entry (E1, c)) the cells from c on are Q ++ [0] if c is
    a 0 and Q ++ (1 0)^n... no: if c is a 1 its pairs are already there and
    the late 0 is not, which is Grill Tag's next queue with c put back.
    Returns (words, halts)."""
    out = []
    qs = []
    for q in grill_steps(runs, word):
        qs.append(tuple(q))
        if len(qs) > limit:
            break
    halts = len(qs) <= limit
    for k, q in enumerate(qs[:limit]):
        if q[0] == 0:
            out.append(q + (0,))
        else:
            n = runs[k % len(runs)]
            out.append(q + (0,) + (1, 0) * n)
    if halts:
        out.append((0,))
    return out, halts


INV = Design('INV', ['L0', 'L1', 'R0', 'R1', 'E0', 'E1', 'A', 'W'], ['_', '0', '1'], INV_RULES,
             'L0', encode, {('E1', '0'), ('E1', '1')}, read_from)

SMALL = [([0], []), ([0], [0]), ([0], [1, 0]), ([1], [1, 0]), ([3], [1, 0]), ([1], [1, 0, 1, 0]),
         ([0, 2], [1, 0, 0, 1, 0]), ([1, 1], [0, 1, 0, 1, 0]),
         ([0, 1, 1, 2], [1, 0, 1, 0, 0, 1, 0, 1, 0, 0]), ([7], [0, 1, 0]),
         ([0, 0, 0, 0], [1, 0] * 4), ([2, 0, 0, 2, 0, 0, 1, 3], [1, 0, 0, 1, 0, 1, 0])]


def check(design, runs, word, limit=120, max_steps=3 * 10 ** 6):
    assert spaced(word), word
    enc = design.encode(runs, word)
    if enc is None:
        return 'skip', 0, 0
    ref, halts = want(runs, word, limit)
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


if __name__ == '__main__':
    print('spec:', spec(INV), ' entries:', INV.entries(), ' unused:', INV.unused())
    ok = 0
    for runs, word in SMALL:
        r = check(INV, runs, word, 80, 10 ** 6)
        print(runs, word, r)
        ok += r[0] != 'skip'
    print(ok, 'small cases agree')
    if len(sys.argv) > 1:
        tape, head = encode([1, 1], [1, 0])
        INV.trace(tape, head, int(sys.argv[1]))
