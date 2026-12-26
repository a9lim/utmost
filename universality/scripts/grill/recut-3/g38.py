"""G38: three states, eight symbols, on the Grill Tag architecture.

Notes: ../../../grill/recut-3-states.md, section 4.

The machine does not run Grill Tag cell for cell. Its language ("skip
tag"): read a cell with run i; on a 1 append `1^n 0` and skip run i + 1.
On a Grill Tag queue with no `11` in which every 1 is followed by a 0 (true
of everything Grill Tag appends), drop the 0 after each 1: the skip tag
then tracks Grill Tag exactly, a 1 standing for the pair `1 0`. The grill
`0 (10)^n` becomes `0 1^n`, appended here one cell late as `1^n 0`, so the
tape holds mu(queue) ++ [0].

    python3 g38.py            # small cases and traces
"""
import sys

from bench import Design, REG, register

LOW = {'s': 0, 't': 1}

G38_RULES = REG + """
R0 s -> S R R0      # cross: lower -> upper, no inversion
R0 t -> T R R0
R1 s -> S R R1
R1 t -> T R R1
L S -> s L L        # return: upper -> lower
L T -> t L L
L s -> S L L        # a cell no R state crossed: mark it (the head, or a gate
L t -> T L L        #   an R state passed)
R0 S -> S L L       # c = 0 on a closed gate: nothing
R0 T -> t R R0      # c = 0 on an open gate: go and append a 1
R1 T -> s R R1      # c = 1 on an open gate: go and append a 0, gate closes
R1 S -> S R L       # c = 1 on a closed gate: dequeue (L marks the next cell)
R0 W -> T R R0      # append a 1 (L lowers it) ...
R1 W -> S R R0      # append a 0 ...
R0 _ -> W L L       # ... and the end marker again
L W -> halt         # the bounce found no cell
"""


def mu(q):
    """Drop the 0 that follows each 1."""
    out, i = [], 0
    while i < len(q):
        out.append(q[i])
        if q[i] == 1:
            assert i + 1 < len(q) and q[i + 1] == 0, ('no 0 after a 1', q)
            i += 1
        i += 1
    return out


def commands(runs):
    """Run n is `0^n 1`; the stream starts on the 1 that ends the last run,
    because that 1 is the dequeue of the first cell."""
    s = []
    for n in runs:
        s += [0] * n + [1]
    return [s[-1]] + s[:-1]


def encodable(runs):
    n = sum(r + 1 for r in runs)
    return n & (n - 1) == 0


def prepare(runs, word):
    """Run Grill Tag for len(word) steps, so that every cell left was
    appended by Grill Tag; rotate the program to the pointer reached."""
    q, k = list(word), 0
    for _ in range(len(word)):
        b = q.pop(0)
        if b:
            q += [0] + [1, 0] * runs[k % len(runs)]
        k += 1
    p = k % len(runs)
    return list(runs[p:]) + list(runs[:p]), q


def encode(runs, word):
    if not encodable(runs):
        return None
    runs2, q = prepare(runs, word)
    reg = register(commands(runs2))
    tape = ['_'] + [str(c) for c in reg] + ['S'] + ['st'[b] for b in mu(q) + [0]] + ['W']
    return tape, 0


def read(tape, head):
    out, i = [], head + 1
    while tape[i] in LOW:
        out.append(LOW[tape[i]])
        i += 1
    assert tape[i] == 'W', ''.join(tape)
    return tuple(out)


G38 = Design('G38', ['L', 'R0', 'R1'], ['_', '0', '1', 's', 't', 'S', 'T', 'W'], G38_RULES,
             'L', encode, {('R1', 'S')}, read)


def expected(runs, word, limit):
    """The unread words the machine must show at its dequeues, from Grill
    Tag itself: after the prepared steps, Grill Tag's queue Q at every step
    the machine does not skip, as mu(Q) ++ [0]; then (0,) and () if Grill
    Tag empties. Returns (words, halts)."""
    runs2, q = prepare(runs, word)
    out, k = [], 0
    while len(out) < limit:
        if not q:
            return out + [(0,), ()], True
        out.append(tuple(mu(q) + [0]))
        b = q.pop(0)
        if b:
            q += [0] + [1, 0] * runs2[k % len(runs2)]
            k += 1
            z = q.pop(0)            # the machine skips this step: a 0, run k
            assert z == 0
        k += 1
    return out, False


def check(runs, word, limit=300, max_steps=3 * 10 ** 6, design=G38):
    enc = design.encode(runs, word)
    if enc is None:
        return 'skip', 0, 0
    want, halts = expected(runs, word, limit)
    status, steps, words = design.run(enc[0], enc[1], max_steps, limit + 2)
    ctx = (runs, word)
    if halts:
        assert status == 'halt', ctx + ('reference halts, machine: ' + status, steps)
        assert words == want, ctx + ('trace differs', words[:4], want[:4])
        return 'halt', steps, len(want)
    assert status in ('steps', 'words'), ctx + ('reference runs on, machine: ' + status,)
    n = min(len(words), len(want))
    assert n > 0 and words[:n] == want[:n], ctx + ('trace differs', words[:4], want[:4])
    return 'run', steps, n


if __name__ == '__main__':
    print('spec:', G38.spec(), ' entries:', G38.entries(), ' unused:', G38.unused())
    for runs, word in [([0], []), ([0], [0]), ([0], [1]), ([1], [1]), ([3], [1]), ([1], [1, 1]),
                       ([0, 2], [1, 0, 1]), ([1, 1], [0, 1, 1]), ([0, 1, 1, 2], [1, 1, 0, 1, 1, 0]),
                       ([2, 0, 3, 1], [1, 1, 1]), ([7], [0, 1])]:
        print(runs, word, check(runs, word, 80, 10 ** 6))
    if len(sys.argv) > 1:
        tape, head = encode([1, 1], [1])
        G38.trace(tape, head, int(sys.argv[1]))
