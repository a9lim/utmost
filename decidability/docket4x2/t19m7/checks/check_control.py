"""Compile arbitrary six-state transitions into one T19 J input prefix.

The macro and instruction strings in this file are in execution order.
Use wire() to convert an instruction string to ordinary bits in tape order.
"""

from functools import lru_cache

from automaps import C, D, Q, R, act, generate, getmap, rawact
from iterate import J

CYCLE = (1, 2, 3, 4, 5, 6, 0)
MOVE = (6, 1, 2, 3, 4, 5, 2)
MACROS = {"C": C, "D": D}
GEN = {"C": CYCLE, "D": MOVE}


def expand(script):
    return "".join(MACROS[c] for c in script)


def wire(instructions):
    # T means call J, 0 means prepend one. Read the tape in reverse order.
    return instructions[::-1].replace("T", "11")


def wrap(body):
    """Tape prefix for one J. The body is already in tape order."""
    return "1" + wire(C * 6) + body + wire("0" + C * 6) + "01"


@lru_cache(maxsize=1)
def programs():
    return generate(Q, [CYCLE, MOVE], 6)


def fixed(f):
    """Unwrapped code in tape order, suitable for composition."""
    return wire(expand(programs()[tuple(f)]))


def prefix(f):
    """Apply J to prefix(f) + R[i] + x for any i < 6 and payload x."""
    return wrap(fixed(f))


def check():
    assert len({x[:6] for x in R}) == 7
    for name in MACROS:
        assert getmap(Q, [act(MACROS[name], x) for x in Q]) == GEN[name]
        assert getmap(R, [rawact(MACROS[name], x) for x in R]) == GEN[name]
    rows = programs()
    assert len(rows) == 6**6
    assert sum(len(set(f)) == 6 for f in rows) == 720
    assert max(map(len, rows.values())) == 68
    for f, script in rows.items():
        current = list(range(6))
        for c in script:
            current = [GEN[c][i] for i in current]
        assert tuple(current) == f
    print(len(rows), "maps including 720 permutations, at most 68 macros")
    # Directly cross-check examples against the ordinary two-rule recursion.
    for f in [
        tuple(range(6)),
        (1, 0, 2, 3, 4, 5),
        (0, 2, 4, 1, 2, 0),
        max(rows, key=lambda g: len(rows[g])),
    ]:
        p = prefix(f)
        for i in range(6):
            w = p + R[i]
            y = J(w)
            assert y.startswith(R[f[i]])
            for x in ["1", "00", "1001", "00111001101"]:
                assert J(w + x) == y + x
            J.cache_clear()
        print(f, "uses", len(p), "prefix bits")


if __name__ == "__main__":
    check()
