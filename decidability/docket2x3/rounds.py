"""Round maps of the three quadratic walk-and-sweep machines of the (2, 3)
docket, checked against the machines themselves.

    python3 rounds.py [length]

A word is the tape left of the right frontier, written left to right, blank
to its left. One round takes a word to the next word (one cell longer), or
halts, or runs off to the left for ever. See ../targets/2x3-docket.md.
"""
import itertools
import sys

from tm import parse

M1 = "1LB1LA---_2LA0RB1RB"
M2 = "1LA2LB0RA_1RA1LA---"
M3 = "1LA2LB0RA_1RA2LA---"


def round1(w):
    """`1LB1LA---_2LA0RB1RB`. The walk reads the word from the right in
    phase A: a 1 becomes 0; a 0 switches to phase B, where a 0 becomes 1 and
    switches back, and a nonzero cell loses one and turns the walk (a 2 in
    phase A halts). The sweep back appends a 1."""
    w, b = list(w), False
    for i in range(len(w) - 1, -1, -1):
        if not b:
            if w[i] == 2:
                return "halt"
            if w[i] == 1:
                w[i] = 0
            else:
                b = True
        elif w[i] == 0:
            w[i], b = 1, False
        else:
            w[i] -= 1
            return tuple(w) + (1,)
    return "left"


def round23(w, pair):
    """`1LA2LB0RA_1RA1LA---` (pair = (1, 0)) and `1LA2LB0RA_1RA2LA---`
    (pair = (0, 0)). The walk reads the word from the right in tokens: a 0
    becomes 1, a pair 11 becomes `pair`; the walk ends at `01` (the 0 is
    dropped), at a 2 at a token boundary (the 2 is dropped), or halts at
    `21`. The run back appends 11."""
    w = list(w)
    out, i = [], len(w) - 1
    while i >= 0:
        if w[i] == 0:
            out[:0] = [1]
            i -= 1
        elif w[i] == 2:
            return tuple(w[:i] + out + [1, 1])
        elif i == 0 or w[i - 1] == 0:
            return tuple(w[:max(i - 1, 0)] + [1] + out + [1, 1])
        elif w[i - 1] == 2:
            return "halt"
        else:
            out[:0] = list(pair)
            i -= 2
    return "left"


def machine_round(spec, w, kind):
    """One round by running the machine. Machine 1 starts in A on the last
    cell of the word with a 2 after it; the other two start in A on a 0
    after the word with a 1 after that."""
    t = parse(spec)
    n = len(w)
    tape = dict(enumerate(w))
    if kind == 1:
        tape[n], pos = 2, n - 1
    else:
        tape[n], tape[n + 1], pos = 0, 1, n
    q = 0
    for _ in range(100 * (n + 4)):
        s = tape.get(pos, 0)
        if t[q][s] is None:
            return "halt"
        if pos < -2:
            return "left"
        write, move, nq = t[q][s]
        done = (kind == 1 and q == 1 and s == 0 and pos == n + 1) or (kind != 1 and s == 0 and pos == n + 2)
        tape[pos], q = write, nq
        pos += 1 if move == "R" else -1
        if done:
            return tuple(tape.get(i, 0) for i in range(min(tape), n + 1))
    raise RuntimeError("no end of round")


def strip(w):
    if isinstance(w, str):
        return w
    w = list(w)
    while w and w[0] == 0:
        w.pop(0)
    return tuple(w)


if __name__ == "__main__":
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    for name, spec, kind, f in ((M1, M1, 1, round1), (M2, M2, 2, lambda w: round23(w, (1, 0))),
                                (M3, M3, 3, lambda w: round23(w, (0, 0)))):
        bad = count = 0
        for n in range(1, top + 1):
            for w in itertools.product(range(3), repeat=n):
                count += 1
                if strip(f(w)) != strip(machine_round(spec, w, kind)):
                    bad += 1
                    if bad < 4:
                        print("  differs on", w, f(w), machine_round(spec, w, kind))
        print(f"{name}: {count} words up to length {top}, {bad} differences")
