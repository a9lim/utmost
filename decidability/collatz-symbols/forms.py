"""Run a table from unary starts and list the plain forms the run passes.

A plain form: state A on the leftmost non-blank cell, the non-blank cells
contiguous, all of them 1 except possibly the last, which may be the
terminator `term`. Prints, per n, the halt flag, the step count and the
block lengths seen (the count of 1s).

    python3 forms.py TABLE [e [term [nmax]]]

The start for n is 1^(n - e), then the terminator if term > 0, state A on
the first cell.
"""
import sys

SYM = "0123456789"


def parse(spec):
    rows = spec.split("_")
    n = len(rows[0]) // 3
    t = {}
    for q, r in enumerate(rows):
        for s in range(n):
            e = r[3 * s:3 * s + 3]
            if e == "---" or e[2] == "Z":
                t[(q, s)] = None
            else:
                t[(q, s)] = (int(e[0]), 1 if e[1] == "R" else -1, ord(e[2]) - 65)
    return t


def run(t, n, e=0, term=0, fuel=200000):
    tape = {}
    for i in range(n - e):
        tape[i] = 1
    if term:
        tape[max(n - e, 0)] = term
    pos, q, seen = 0, 0, []
    for step in range(fuel):
        s = tape.get(pos, 0)
        if q == 0 and tape:
            lo, hi = min(tape), max(tape)
            if pos == lo and hi - lo + 1 == len(tape):
                vals = [tape[i] for i in range(lo, hi + 1)]
                body = vals[:-1] if term and vals[-1] == term else vals
                if all(v == 1 for v in body) and (not term or vals[-1] == term):
                    seen.append(len(body))
        elif q == 0 and not tape:
            seen.append(0)
        a = t.get((q, s))
        if a is None:
            return True, step + 1, seen
        w, d, q2 = a
        if w:
            tape[pos] = w
        else:
            tape.pop(pos, None)
        pos += d
        q = q2
    return False, fuel, seen


if __name__ == "__main__":
    t = parse(sys.argv[1])
    e = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    term = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    nmax = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    for n in range(1, nmax + 1):
        h, st, seen = run(t, n, e, term)
        print(n, "halt" if h else "----", st, seen[:16])
