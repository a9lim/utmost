"""Probe: does the (2, 7) design of collatz-unary.md fit six symbols?

Takes Madison's (2, 7) table without its symbol 6. The entry (A, 2), which
wrote the 6, is free, and so are up to K further entries; every value of
the free entries is tried. A table passes if, from A on the first cell of
a block of v ones, the first single block of ones it returns to (A on its
first cell, all else blank) is T(v), for v = 2 .. 9, and if the block of
one halts.

    python3 near27.py K        K = 0, 1 or 2 further free entries
"""
import sys
from itertools import combinations, product

BASE = "5RB2RB6LA4LB0RA0RZ---_1LA3RB0RA1LB1LA1RB5RB"
NSYM = 6


def base_table():
    rows = BASE.split("_")
    t = {}
    for q, row in enumerate(rows):
        for s in range(NSYM):
            e = row[3 * s:3 * s + 3]
            t[(q, s)] = None if e == "---" or e[2] == "Z" else (int(e[0]), -1 if e[1] == "L" else 1, ord(e[2]) - 65)
    return t


VALUES = [(w, d, q) for w in range(NSYM) for d in (-1, 1) for q in (0, 1)]


def T(v):
    return v // 2 if v % 2 == 0 else (3 * v + 1) // 2


def first_block(t, v, cap):
    """Run from S(v); return ('S', u) at the first later S form, 'halt', or None."""
    tape = {i: 1 for i in range(v)}
    pos, q = 0, 0
    for step in range(cap):
        s = tape.get(pos, 0)
        if step and q == 0 and s == 1 and (pos - 1) not in tape:
            n = len(tape)
            if all(x == 1 for x in tape.values()) and max(tape) - pos + 1 == n:
                return ("S", n)
        a = t[(q, s)]
        if a is None:
            return "halt"
        w, d, q2 = a
        if w:
            tape[pos] = w
        else:
            tape.pop(pos, None)
        pos += d
        q = q2
        if len(tape) > 60:
            return None
    return None


def halts(t, v, cap):
    tape = {i: 1 for i in range(v)}
    pos, q = 0, 0
    for _ in range(cap):
        a = t[(q, tape.get(pos, 0))]
        if a is None:
            return True
        w, d, q2 = a
        if w:
            tape[pos] = w
        else:
            tape.pop(pos, None)
        pos += d
        q = q2
    return False


def passes(t):
    for v, cap in ((3, 300), (2, 100), (5, 600), (4, 300), (7, 1200), (6, 600), (9, 2000), (8, 800)):
        if first_block(t, v, cap) != ("S", T(v)):
            return False
    return halts(t, 1, 5000)


def show(t):
    return "_".join("".join("---" if t[(q, s)] is None else "%d%s%s" % (t[(q, s)][0], "L" if t[(q, s)][1] < 0 else "R", "AB"[t[(q, s)][2]]) for s in range(NSYM)) for q in range(2))


if __name__ == "__main__":
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    t0 = base_table()
    others = [e for e in t0 if t0[e] is not None and e != (0, 2)]
    tried = found = 0
    for extra in combinations(others, K):
        free = [(0, 2)] + list(extra)
        for vals in product(VALUES, repeat=len(free)):
            t = dict(t0)
            for e, v in zip(free, vals):
                t[e] = v
            tried += 1
            if passes(t):
                found += 1
                print("PASS", show(t), "free:", ["AB"[q] + str(s) for q, s in free])
    print("K =", K, "tables tried:", tried, "passing:", found)
