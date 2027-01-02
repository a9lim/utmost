"""Cross-check T19Row and T19Counter using the actual T19 transitions."""

from itertools import product
from collections import Counter

from check_control import wire
from formula import TABLE, stream
from iterate import J
from row import S, U, G, P, code, check
from history import rawact, inst, residual

INC = "T00TT00T00T000T00TT000TT00"
CELL = "100101111011110010000010001000100010"
DEC = "TT00T0TT0T0T0TT00"
WRITE = ["TT00T0TT000TTT0T0", DEC]


def physical(p, data, fuel=3000000):
    """Data after 11. Head on the final bit of the left program in tape order."""
    left = "111" + stream(wire(p))[::-1]
    tape = left + "11" + data
    head = len(left) - 1
    cells = bytearray(map(int, tape))
    state = 0
    for steps in range(fuel):
        if head == len(cells):
            cells.append(0)
        if head < 0:
            cells.insert(0, 0)
            head = 0
        if state == 0 and not any(cells[: head + 1]):
            return "left", steps
        if state == 1 and cells[head] == 1:
            v = cells[head:].rstrip(b"\x00")
            if v == b"\x01":
                return "glide", steps
            if v == bytes([1, 1, 1, 0, 0, 1]):
                return "wall", steps
        t = TABLE[state][cells[head]]
        if t is None:
            return "halt", steps + 1
        val, delta, state = t
        cells[head] = val
        head += delta
    raise RuntimeError(f"ran out of fuel at {steps + 1} steps")


def trial(p, initial, cont, expected):
    tag, elapsed = physical(p, initial)
    assert (tag == "halt") == expected, (p, initial, expected, tag)
    packed = "1" + wire(p) + "01" + cont
    assert (J(packed) is not None) == expected
    return tag, elapsed


def prefixes(word):
    c = 0
    for b in word:
        c += 1 if b == "+" else -1
        if c < 0:
            return False
    return True


def test(depth=8):
    check()
    assert rawact(INC, S) == S + CELL
    assert rawact("T", CELL) == S + G[2]
    for b, p in enumerate(WRITE):
        r = residual(p, S)
        assert "0" not in r and inst(r) == "T" + P[2] + P[b]
    assert len(stream(wire(INC))) == 36
    assert all(len(stream(wire(p))) == 26 for p in WRITE)
    print("left blocks in tape order")
    for p in [INC, *WRITE]:
        print(p, stream(wire(p))[::-1])
    c = Counter()
    for m, n in product(range(depth + 1), repeat=2):
        for v in [[], [0, 1, 2]]:
            x = code(v) + U * n + "1"
            tag, _ = trial(DEC * m, S + x, code(v) + U * (n + 1) + "1", m <= n)
            c[tag] += 1
    print("comparison", dict(c))
    c = Counter()
    for k in range(depth + 1):
        for word in product("+-", repeat=k):
            p = "".join(INC if b == "+" else DEC for b in word)
            tag, _ = trial(p, S + "1", U + "1", prefixes(word))
            c[tag] += 1
        J.cache_clear()
    print("counter", dict(c))
    c = 0
    for k in range(depth + 1):
        for word in product((0, 1), repeat=k):
            p = "".join(WRITE[b] for b in word)
            row = "".join(G[b] + G[2] for b in word[::-1])
            assert rawact(p, S + U * k) == S + row
            c += 1
    print("writes", c, "binary rows")


if __name__ == "__main__":
    test()
