"""Check of three unary 3x+1 machines posted by Madison (@madis_sins), 2026-12-26.

Each starts in A on the first cell of a block of n ones on a blank tape.
For every n tested, the run's rest configurations are compared with the
orbit of n under the shortcut map T (v/2, or (3v+1)/2), in order, and the
machine must halt at its stated entry and nowhere else.

    python3 unary3.py [N]        every n <= N (default 40)

The machines are unary, so a run from n costs about the square of the
largest value on the orbit: keep N small. This is a check of the forms
written in ../collatz-unary.md, not of the machines; the Lean proofs are
what settles those.
"""
import sys

SPECS = {
    "43": "1LD0RB0RZ_2RC1RC0RB_2LA0RC1LC_1LA1LB1RB",
    "34": "0RA0RB1LB1RC_3RC2RC1LA---_1LC2RC0LA0RZ",
    "27": "5RB2RB6LA4LB0RA0RZ---_1LA3RB0RA1LB1LA1RB5RB",
}
HALT_AT = {"43": (0, 2), "34": (2, 3), "27": (0, 5)}


def parse(spec):
    rows = spec.split("_")
    n = len(rows[0]) // 3
    t = {}
    for q, row in enumerate(rows):
        for s in range(n):
            e = row[3 * s:3 * s + 3]
            t[(q, s)] = None if e == "---" or e[2] == "Z" else (int(e[0]), -1 if e[1] == "L" else 1, ord(e[2]) - 65)
    return t


def T(v):
    return v // 2 if v % 2 == 0 else (3 * v + 1) // 2


def orbit(v):
    out = [v]
    while v != 1:
        v = T(v)
        out.append(v)
    return out


def rest(name, q, pos, tape):
    """The value a configuration stands for if it is a rest form, else None."""
    if name == "27":
        # A on the first cell of a single block of ones
        if q == 0 and tape and all(x == 1 for x in tape.values()):
            lo, hi = min(tape), max(tape)
            if pos == lo and hi - lo + 1 == len(tape):
                return len(tape)
    elif name == "34":
        # C on the blank just right of a block of twos: m twos stand for m + 1
        if q == 2 and pos not in tape and tape and all(x == 2 for x in tape.values()):
            lo, hi = min(tape), max(tape)
            if pos == hi + 1 and hi - lo + 1 == len(tape):
                return len(tape) + 1
    elif name == "43":
        # C on a blank, z blanks right of a lone 1: z blanks stand for z + 2
        if q == 2 and pos not in tape and len(tape) == 1:
            (p, x), = tape.items()
            if x == 1 and pos > p:
                return pos - p - 1 + 2
    return None


def check(name, n, cap=10 ** 9):
    t = parse(SPECS[name])
    tape = {i: 1 for i in range(n)}
    pos, q, steps = 0, 0, 0
    want = orbit(n)
    # (3, 4) and (4, 3) pass no rest form for the start itself or for 1
    if name == "34":
        want = [v for v in want[1:] if v >= 2] if n >= 2 else []
        if n >= 2:
            want = [n] + want
    if name == "43":
        want = [v for v in want if v >= 2]
    seen = []
    used = set()
    while steps < cap:
        s = tape.get(pos, 0)
        v = rest(name, q, pos, tape)
        if v is not None:
            seen.append(v)
        used.add((q, s))
        a = t[(q, s)]
        if a is None:
            assert (q, s) == HALT_AT[name], (name, n, "halt at", q, s)
            assert seen == want, (name, n, seen[:12], want[:12])
            return steps + 1, used
        w, d, q2 = a
        if w:
            tape[pos] = w
        else:
            tape.pop(pos, None)
        pos += d
        q = q2
        steps += 1
    raise AssertionError((name, n, "no halt within cap"))


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    for name in ("43", "34", "27"):
        total, used = 0, set()
        counts = []
        for n in range(1, N + 1):
            st, u = check(name, n)
            total += st
            used |= u
            if n <= 9:
                counts.append(st)
        t = parse(SPECS[name])
        unused = sorted("ABCD"[q] + str(s) for (q, s) in t if (q, s) not in used)
        print(name, "ok: n <=", N, ";", total, "steps; n = 1..9:", counts, "; entries never read:", unused)
