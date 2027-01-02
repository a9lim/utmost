"""Cross-check M7 loops from A on 1[1] complement(w).

python3 check_sister.py 1000010001010
python3 check_sister.py --queue +10 +0F .01 .01 .01
python3 check_sister.py
"""

from itertools import product
from collections import Counter
import sys
from sister import jopen, flip, step7, inner, verify, drift
from check_fifo import START, packed, next_state

TABLE = (
    (None, (1, -1, 1)),
    ((1, -1, 0), (1, 1, 2)),
    ((1, 1, 3), (0, -1, 2)),
    ((0, 1, 2), (0, -1, 0)),
)


def wall(cells):
    # At C on the first new left cell. The next two zeros frame the word.
    if len(cells) >= 3 and cells[1] == 0 and cells[2] == 0:
        return flip("".join(map(str, cells[3:])))


def simulate(w, fuel=3000000, limit=100):
    cells = bytearray(map(int, "11" + flip(w)))
    head = 1
    state = 0
    logs = []
    for n in range(fuel):
        if head < 0:
            cells.insert(0, 0)
            head = 0
            if state == 2:
                v = wall(cells)
                if v is not None:
                    logs.append((n, v))
                    if drift("1" + v):
                        return "drift", n, logs
                    if len(logs) > limit:
                        return "limit", n, logs
        if head == len(cells):
            assert state in (2, 3)
            return "sweep", n, logs
        t = TABLE[state][cells[head]]
        if t is None:
            return "halt", n + 1, logs
        a, d, state = t
        cells[head] = a
        head += d
    raise RuntimeError(f"ran out of fuel after {fuel} steps")


def predict(w, limit=100):
    log = []
    for _ in range(limit + 1):
        log.append(w)
        if drift("1" + w):
            return "drift", log
        if len(log) > limit:
            return "limit", log
        v = jopen(w)
        if v is None:
            return "sweep", log
        if v[0] == "0":
            return "halt", log
        assert len(v) == len(w) + 2
        w = v[1:]


def test(w, show=False, full=False):
    mode, moves, visits = simulate(w)
    tag, log = predict(w)
    assert mode == tag, (w, mode, tag)
    assert log == [u for _, u in visits], (w, log, visits)
    assert visits[0][0] == 4
    if show:
        print("M7 in A on", 2 + len(w), "cells")
        if full or len(w) <= 80:
            print("1[1]" + flip(w))
        for t, x in visits:
            print(f"  step {t:>8}  w =", x if full or len(x) <= 80 else x[:48] + "…")
        print("Outcome", mode, "after", moves, "steps")
    return mode


def case(cmds, full=False):
    v = START
    for cmd in cmds:
        v = next_state(v, cmd)
    w = "101" + packed(START, cmds)
    print("Queue program", " ".join(cmds))
    out = test(w, True, full)
    assert out == ("halt" if len(v) == 1 else "drift")
    return w


def exhaustive(n=14):
    verify(n + 1)
    results = Counter()
    for i in range(n + 1):
        for v in product("01", repeat=i):
            w = "".join(v)
            results[test(w)] += 1
    print("Direct M7", dict(results))
    for k in range(10):
        for x in ("", "0", "1", "1001110"):
            assert test("1000010001" + "0" * (2 * k + 1) + "10" + x) == "drift"
    for k in range(1, 9):
        for x in ("", "01010", "1111"):
            w = "1" * k + "0100" + x
            y = inner("0" + flip(w))
            t = jopen(w)
            assert y == ("0" + flip(t) if t else None)
    a = ["+10", "+0F", ".01", ".01", ".01"]
    case(a)
    case(a + [".00", "+11"])


if __name__ == "__main__":
    args = sys.argv[1:]
    sys.setrecursionlimit(50000)
    if not args:
        exhaustive()
    elif args[0] == "--queue":
        case([v for v in args[1:] if v != "--tape"], "--tape" in args)
    elif len(args) == 1 and set(args[0]) <= set("01"):
        test(args[0], True, True)
    else:
        raise SystemExit(__doc__)
