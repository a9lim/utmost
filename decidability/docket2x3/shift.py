"""The shift machines `1LA2LB0RA_1RA1LA---` and `1LA2LB0RA_1RA2LA---`: what
the proofs in ../../lean/Decidability/M2N3/Shift1.lean and Shift2.lean rest
on, checked on the machines, and two counts of rounds.

    python3 shift.py [length]

A round start is `A` on a 0 with a 1 and blanks to its right. Left half-tapes
are lists with the nearest cell first, as in the Lean.

1. The tail. What the rounds add right of the word they started from has
   three forms for the first machine and two for the second. Every walk
   passes a tail, in `A` or in `B` according to the form, and after the round
   the tail has the next form.
2. Rounds until the nearest 2 is settled (the machine halts there or erases
   it), over all words of 0s and 1s of each length behind one 2.
3. Rounds in a row that turn right of the leftmost turn so far, on random
   words. For the first machine this grows with the length of the word (12,
   33, 61, 85 at lengths 15, 30, 60, 120 in one sample), so a round does not
   always use up a cell of the word.
"""
import itertools
import random
import sys

from rounds import round23
from tm import parse

M1 = "1LA2LB0RA_1RA1LA---"
M2 = "1LA2LB0RA_1RA2LA---"


def tails(spec, c):
    """The forms of the tail with `c` blocks: name, cells, the state the walk
    passes it in, and the names of the form after the round: when the walk
    goes on, and (walks in `B` only) when it ends on the cell beyond."""
    if spec == M1:
        q = [1, 1] + [0, 1, 1] * c
        return [("nil", [], "A", ("even", 0), None),
                ("even", q, "A", ("odd", c), None),
                ("odd", q + [0, 1], "B", ("zero", c + 1), ("even", c + 1)),
                ("zero", q + [0], "A", ("even", c + 1), None)]
    q = [1, 1] + [0, 0, 1, 1] * c
    return [("nil", [], "A", ("ones", 0), None),
            ("ones", q, "A", ("zeros", c), None),
            ("zeros", q + [0, 0], "A", ("ones", c + 1), None)]


def tail(spec, name, c):
    return next(t[1] for t in tails(spec, c) if t[0] == name)


def to_round_start(table, left, steps=10 ** 6):
    """Run from the round start with `left` to the next round start. Returns
    its left half-tape, or "halt"."""
    left, head, right, q = list(left), 0, [1], 0
    first = True
    for _ in range(steps):
        if not first and q == 0 and head == 0 and right == [1]:
            return left
        first = False
        a = table[q][head]
        if a is None:
            return "halt"
        w, d, p = a
        if d == "L":
            right.insert(0, w)
            head = left.pop(0) if left else 0
        else:
            left.insert(0, w)
            head = right.pop(0) if right else 0
            while right and right[-1] == 0:
                right.pop()
        q = p
    raise RuntimeError("no round start")


def check_tails(spec, top):
    table = parse(spec)
    bad = count = 0
    for c in range(top + 1):
        for name, cells, state, on, ends in tails(spec, c):
            # A 2 beyond the tail: a walk in A erases it, a walk in B halts.
            got = to_round_start(table, cells + [2, 1, 0, 2])
            want = tail(spec, *on) + [1, 0, 2] if state == "A" else "halt"
            count += 1
            bad += got != want
            if state == "B":
                # A 1 beyond: the pair is completed and the walk goes on to the 2.
                got = to_round_start(table, cells + [1, 2, 1])
                kept = 1 if spec == M1 else 0
                count += 1
                bad += got != tail(spec, *on) + [kept, 1]
                # A 0 beyond: the walk ends there, and the 0 is a 1 after.
                got = to_round_start(table, cells + [0, 2, 1])
                count += 1
                bad += got != tail(spec, *ends) + [1, 2, 1]
    print(f"{spec}: tails with up to {top} blocks, {count} rounds, {bad} differences")


def rounds_to_settle(u, pair):
    """Rounds from the word `2 u` until the machine halts or the 2 is gone."""
    w, k = (2,) + u, 0
    while True:
        w = round23(w, pair)
        k += 1
        if isinstance(w, str) or 2 not in w:
            return k


def turn(w):
    """Where the walk over `w` ends: the index of the cell that is dropped."""
    i = len(w) - 1
    while i >= 0:
        if w[i] == 0:
            i -= 1
        elif w[i] == 2 or i == 0 or w[i - 1] != 1:
            return i if w[i] == 2 else i - 1
        else:
            i -= 2
    return -1


if __name__ == "__main__":
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    for spec in (M1, M2):
        check_tails(spec, 8)
    for spec, pair in ((M1, (1, 0)), (M2, (0, 0))):
        most = [max(rounds_to_settle(u, pair) for u in itertools.product((0, 1), repeat=n))
                for n in range(top + 1)]
        print(f"{spec}: most rounds behind one 2, lengths 0 to {top}: {most}")
    random.seed(1)
    for spec, pair in ((M1, (1, 0)), (M2, (0, 0))):
        longest = 0
        for _ in range(4000):
            w = (2,) + tuple(random.randint(0, 1) for _ in range(random.randint(1, 30)))
            low, run = None, 0
            while not isinstance(w, str) and 2 in w:
                j = turn(w)
                low, run = (j, 0) if low is None or j < low else (low, run + 1)
                longest = max(longest, run)
                w = round23(w, pair)
        print(f"{spec}: longest run of rounds right of the leftmost turn, words up to 30: {longest}")
