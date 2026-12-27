"""Small Turing machine simulator in the repo's table format.

Rows of states joined by `_`; each entry is write/move/next (`1RB`), `---`
or a next-state letter `Z` for the halt. Symbols are `0-9a-z`, 0 the blank.
Taking the halt is one step and leaves the tape as it is.
"""
import sys

SYM = "0123456789abcdefghijklmnopqrstuvwxyz"


def parse(spec):
    rows = spec.strip().split("_")
    m = len(rows)
    n = len(rows[0]) // 3
    tab = []
    for r in rows:
        assert len(r) == 3 * n, (spec, r)
        row = []
        for i in range(n):
            e = r[3 * i:3 * i + 3]
            if e == "---" or e[2] == "Z":
                row.append(None)
            else:
                w = SYM.index(e[0])
                d = 1 if e[1] == "R" else -1
                q = ord(e[2]) - 65
                assert w < n and q < m, e
                row.append((w, d, q))
        tab.append(row)
    return tab


def run(tab, tape, pos=0, state=0, fuel=10**7, watch=None):
    """tape: list of symbols (finite support), pos: index into it.
    Returns (halted, steps, tape, pos, state). `watch(state, tape, pos, steps)`
    is called before every step if given."""
    tape = list(tape)
    steps = 0
    while steps < fuel:
        if pos < 0:
            tape[0:0] = [0] * 64
            pos += 64
        elif pos >= len(tape):
            tape.extend([0] * 64)
        if watch is not None:
            watch(state, tape, pos, steps)
        a = tab[state][tape[pos]]
        steps += 1
        if a is None:
            return True, steps, tape, pos, state
        tape[pos] = a[0]
        pos += a[1]
        state = a[2]
    return False, steps, tape, pos, state


def show(tape, pos, state):
    lo = 0
    while lo < len(tape) and tape[lo] == 0 and lo < pos:
        lo += 1
    hi = len(tape)
    while hi > 0 and tape[hi - 1] == 0 and hi - 1 > pos:
        hi -= 1
    s = ""
    for i in range(lo, hi):
        c = SYM[tape[i]]
        s += ("[" + chr(65 + state) + "]" + c) if i == pos else c
    return s


def trace(tab, tape, pos=0, state=0, fuel=200):
    def w(q, t, p, s):
        print(f"{s:5d} {show(t, p, q)}")
    return run(tab, tape, pos, state, fuel, w)


if __name__ == "__main__":
    M7 = "1LE0RB_1RF1RC_1LD0RC_0LE0RA_1LA1LB_0RZ1RG_1LC0RG"
    tab = parse(M7)
    print([run(tab, [1] * n)[1] for n in range(1, 10)])
