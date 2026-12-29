"""A small simulator for standard-format tables (bbchallenge style).

    parse(spec) -> {(q, s): (write, move, next) | None for halt}
    run(tab, tape, pos, q, fuel, watch=None) -> (status, steps, tape, pos, q)

`tape` is a dict cell -> symbol (0 = blank). `watch(tape, pos, q, t)` is
called before every step and may return a value to collect; run() returns
the list of collected values as `marks`. Halting entries are `---`-free
strings whose next state is not a state of the table (Z, H, ...), or the
bbchallenge `*Z` / `---` forms when HALT_DASH is set.
"""


def parse(spec, dash_halts=False):
    rows = spec.strip().split("_")
    m = len(rows)
    k = len(rows[0]) // 3
    tab = {}
    for q, row in enumerate(rows):
        for s in range(k):
            e = row[3 * s:3 * s + 3]
            if e == "---":
                tab[(q, s)] = None if dash_halts else "undef"
                continue
            w, d, nq = e[0], e[1], e[2]
            nqi = ord(nq) - ord("A")
            if nqi >= m or nqi < 0:
                tab[(q, s)] = None
            else:
                tab[(q, s)] = (int(w), 1 if d == "R" else -1, nqi)
    return tab, m, k


def run(tab, tape, pos, q, fuel, watch=None):
    tape = dict(tape)
    marks = []
    for t in range(fuel):
        if watch is not None:
            v = watch(tape, pos, q, t)
            if v is not None:
                marks.append(v)
        s = tape.get(pos, 0)
        e = tab.get((q, s), "undef")
        if e is None:
            return "halt", t + 1, tape, pos, q, marks
        if e == "undef":
            return "undef", t, tape, pos, q, marks
        w, d, nq = e
        if w:
            tape[pos] = w
        else:
            tape.pop(pos, None)
        pos += d
        q = nq
    return "fuel", fuel, tape, pos, q, marks


def collatz_T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def collatz_U(n):
    return n // 2 if n % 2 == 0 else 3 * n + 1


def orbit(n, f=collatz_T):
    out = [n]
    while n != 1:
        n = f(n)
        out.append(n)
    return out
