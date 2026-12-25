"""Macro maps of five (2, 3) docket machines, checked against the machines.

Each of these machines, with the head in state B on the blank just right of
the support, walks left through the support, turns, sweeps back right and
arrives in state B on the blank one cell further right. The walk is a
transducer with two states; `MAPS` gives it per machine as the net effect on
each cell, on words over the two symbols the sweep leaves (written 0 and 1
here; `sym` says which tape symbols they are). `check` runs the machine from
random words and compares; `python3 macro.py` runs it for all five.

A walk that leaves the word on the left without turning is the other case:
the machine then reads cells the sweep has not written, and halts there, or
turns there, or runs left over blanks for ever.
"""
import random
import sys

from tm import parse, Run

# machine -> (symbols standing for 0 and 1, walk, symbol appended)
# walk: {(state, bit): (new bit, next state or None to turn)}, read from the
# right end leftward, starting in state 'A'.
MAPS = {
    "1LA---2LB_1LA2RB0RB": ((0, 2), {("A", 0): (1, "A"), ("A", 1): (0, "B"), ("B", 0): (1, "A"), ("B", 1): (0, None)}, 1),
    "1LA---2LB_2LA2RB0RB": ((0, 2), {("A", 0): (1, "A"), ("A", 1): (0, "B"), ("B", 0): (0, "A"), ("B", 1): (0, None)}, 0),
    "1LA2LB---_2LA1RB0RB": ((0, 1), {("A", 0): (1, "A"), ("A", 1): (0, "B"), ("B", 0): (0, "A"), ("B", 1): (1, None)}, 0),
    "1LB---2LB_1LA2RB0RB": ((0, 2), {("A", 0): (1, "B"), ("A", 1): (0, "B"), ("B", 0): (1, "A"), ("B", 1): (0, None)}, 1),
    "1LB1LA---_2LA0RB1RB": ((0, 1), {("A", 0): (0, "B"), ("A", 1): (0, "A"), ("B", 0): (1, "A"), ("B", 1): (0, None)}, 1),
}


def step(spec, w):
    """The word after one round, or None if the walk leaves it on the left."""
    _, walk, last = MAPS[spec]
    w = list(w)
    q = "A"
    for i in range(len(w) - 1, -1, -1):
        w[i], q = walk[(q, w[i])]
        if q is None:
            return w + [last]
    return None


def machine_round(spec, w):
    """The same by running the machine: from B on the blank right of the word
    to the next time B stands on a blank with nothing to its right and the
    support has grown by one cell."""
    sym = MAPS[spec][0]
    cells = [sym[b] for b in w] + [0]
    r = Run(parse(spec), 1, cells, len(w))
    start = r.pos
    while r.step():
        if r.pos < start - len(w):
            return None
        if r.pos == start + 1 and r.q == 1 and r.s == 0 and not any(r.right):
            back = {sym[0]: 0, sym[1]: 1}
            return [back.get(x, 9) for x in r.left[-(len(w) + 1):]]
    return None


def check(spec, trials=2000, seed=1):
    rng = random.Random(seed)
    bad = 0
    for _ in range(trials):
        w = [rng.randint(0, 1) for _ in range(rng.randint(0, 14))]
        a, b = step(spec, w), machine_round(spec, w)
        if a != b:
            bad += 1
            if bad <= 3:
                print("  differs on", w, a, b)
    return bad


def rounds(spec, w, cap=10**6):
    n = 0
    while n < cap:
        nxt = step(spec, w)
        if nxt is None:
            return n, w
        w = nxt
        n += 1
    return n, w


if __name__ == "__main__":
    for spec in MAPS:
        print(spec, "mismatches:", check(spec))
        print("  rounds from 1^n, n = 1..16:", [rounds(spec, [1] * n)[0] for n in range(1, 17)])
        print("  final length:              ", [len(rounds(spec, [1] * n)[1]) for n in range(1, 17)])
