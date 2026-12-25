"""`---1LA1RB_2RB2LB1RA`: tests for its known non-halting families.

    python3 m1.py <SPAN> [CAP] [SHOW]   classify every start of a span
    python3 m1.py rows                  check the frontier table on random tapes
"""
import sys
from classify import survey

SPEC = "---1LA1RB_2RB2LB1RA"


def blank(side):
    return all(c == 0 for c in side)


def test(q, left, s, right):
    # right escape: B on a blank with nothing to its right
    if q == 1 and s == 0 and blank(right):
        return "right"
    # left cycler, read when B hits the frontier: 0^inf B:[0] 2^a 1 ...
    if q == 1 and s == 0 and blank(left):
        r = right[::-1]
        a = 0
        while a < len(r) and r[a] == 2:
            a += 1
        k = 0
        while a + k < len(r) and r[a + k] == 1:
            k += 1
        if a % 2 == 1 and a >= 3 and k >= 1:
            return "left"
        if a == 2 and k >= 3:
            return "left"
    return None


def frontier(a, W):
    """From `B:[0] 2^a W` with a blank left half-tape, run until B is next on
    a blank with nothing to its left; returns the new `(a, W)`, or None if
    the machine halts or takes more than 500 steps first."""
    table = {(0, 1): (1, -1, 0), (0, 2): (1, 1, 1), (1, 0): (2, 1, 1), (1, 1): (2, -1, 1), (1, 2): (1, 1, 0)}
    tape = {i + 1: 2 for i in range(a)}
    tape.update({a + 1 + i: c for i, c in enumerate(W)})
    pos, q = 0, 1
    for _ in range(500):
        act = table.get((q, tape.get(pos, 0)))
        if act is None:
            return None
        tape[pos], pos, q = act[0], pos + act[1], act[2]
        if q == 1 and tape.get(pos, 0) == 0 and not any(v for k, v in tape.items() if k < pos):
            cells = [tape.get(k, 0) for k in range(pos + 1, max(tape) + 1)]
            b = 0
            while b < len(cells) and cells[b] == 2:
                b += 1
            return b, strip(cells[b:])
    return None


def strip(cells):
    cells = list(cells)
    while cells and cells[-1] == 0:
        cells.pop()
    return cells


def check_rows(trials=300):
    """The two rows of the docket's table, on random `W`."""
    import random
    random.seed(1)
    bad = 0
    for a in range(1, 10):
        for _ in range(trials):
            W = [random.randrange(3) for _ in range(8)]
            if a % 2 == 1:
                want = (2, strip([1] * a + W))
                got = frontier(a, [1] + W)
            else:
                b, rest = a + 3, list(W)
                while rest and rest[0] == 2:
                    b, rest = b + 1, rest[1:]
                want = (b, strip(rest))
                got = frontier(a, [1, 1] + W)
            bad += got != want
    print(f"{9 * trials} cases, {bad} mismatches")


if __name__ == "__main__":
    if sys.argv[1] == "rows":
        check_rows()
        sys.exit(0)
    span = int(sys.argv[1])
    cap = int(sys.argv[2]) if len(sys.argv) > 2 else 5000
    survey(SPEC, span, cap, test, int(sys.argv[3]) if len(sys.argv) > 3 else 40)
