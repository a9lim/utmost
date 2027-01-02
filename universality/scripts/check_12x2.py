"""Cross-check the binary table against its guarded parity queue.

Run python3 universality/scripts/check_12x2.py at the repository root.
This uses physical tape digits throughout. The bit one in a register
means Q, and zero means D. A program is stored as backward differences.
"""

from itertools import product
from random import Random

SPEC = "1RC1RB_0RF0RA_1RE1RD_1RB1RC_0LK0RH_0RG0LK_---1LE_0RI1RH_0RJ1RI_0RL1RH_0LL1LK_0RA1LK"
TABLE = {
    (q, str(s)): (a, 1 if d == "R" else -1, t)
    for q, row in zip("ABCDEFGHIJKL", SPEC.split("_"))
    for s, (a, d, t) in enumerate(zip(*[iter(row)] * 3))
    if a != "-"
}
TOKENS = ("011111111", "0111111")


def encode(cs):
    """Complement of the repeated differences of the reversed D bits."""
    u = [int(c == "D") for c in reversed(cs)]
    bits = []
    for _ in cs:
        bits.append(str(1 - u[0]))
        u = [x ^ y for x, y in zip(u, u[1:] + u[:1])]
    assert not any(u)
    return "".join("1" + x for x in reversed(bits))


def word(cs, data):
    return "0" + encode(cs) + "0" + data


def command(op, data):
    assert data and "00" not in data and data[-1] == "1"
    if op == "D":
        return data[1:]
    assert op == "Q" and data.startswith("11")
    return data[1:] + TOKENS[data.count("0") % 2]


def run(cs, data, limit):
    assert cs and len(cs) & (len(cs) - 1) == 0
    start = word(cs, data)
    tape = ["0"] * (limit + 3) + list(start) + ["0"] * (9 * limit + 8)
    head, state, steps = limit + 3, "A", 0
    seen = set()
    reg = start[1 : 1 + 2 * len(cs)]
    # Rotate through all the program positions, computing the difference
    # table afresh on the first visit to each one.
    cache = {cs: reg}
    for i in range(limit):
        op = cs[0]
        if data:
            new = command(op, data)
        else:
            assert op == "D"
        for _ in range(6 * (2 * (len(cs) + i) + len(data) + 20)):
            assert 0 <= head < len(tape)
            key = state, tape[head]
            seen.add(key)
            steps += 1
            if key == ("G", "0"):
                assert not data and op == "D"
                return i, data, steps, seen
            tape[head], move, state = TABLE[key]
            head += move
            if state == "A" and head == limit + 2 - i:
                break
        else:
            raise AssertionError("exceeded the bound for one sweep")
        assert data
        data = new
        cs = cs[1:] + cs[0]
        if cs not in cache:
            cache[cs] = encode(cs)
        want = "0" + "11" * (i + 1) + cache[cs] + "0" + data
        assert "".join(tape[head : head + len(want)]) == want
        assert "1" not in tape[:head] and "1" not in tape[head + len(want) :]
    return limit, data, None, seen


def check_tiles():
    halves = ("00101101", "10111000")
    first = [11, 20, 21, 22, 23, 27, 28, 29, 30, 36, 37, 38, 39, 43, 44, 45]
    last = [
        [46, 50, 51, 52, 53, 59, 60, 61, 62, 66, 67, 68, 69, 75, 76, 77],
        [46, 50, 51, 52, 53, 59, 60, 61, 66, 67, 68, 75, 84, 85, 91, 100],
        [50, 51, 52, 59, 66, 67, 75, 84, 91, 100, 101, 102, 103, 107, 108, 109],
        [50, 51, 52, 59, 66, 67, 75, 84, 85, 86, 87, 91, 100, 101, 107, 114],
    ]

    def expand(ts):
        return "".join(TOKENS[int(c)] for c in ts)

    def read(raw, i):
        assert raw[i - 1 : i + 1] == "11"
        return raw[:i].count("0") % 2

    plain = halves[0] * 2
    data = expand(plain)
    assert len(data) == 128
    for (a, b), tail in zip(product(range(2), repeat=2), last):
        tile = halves[a] + halves[b]
        raw = expand(tile)
        assert [read(raw, i) for i in (32, 39, 96, 103)] == [a, a ^ 1, b, b ^ 1]
        taps = first + tail
        assert taps == sorted(set(taps))
        assert "".join(str(read(data, k) ^ (j % 2)) for j, k in enumerate(taps)) == plain + tile
        program = "".join("Q" if i in taps else "D" for i in range(1, 129))
        # Print two units from one plain unit, exercising two full periods.
        n, out, halt, _ = run(program, data * 2, 256)
        assert n == 256 and out == (data + raw) * 2 and halt is None


def main():
    cs = "Q" + "D" * 15
    assert word(cs, "110101") == "0101111111111111111111111111111100110101"
    i, data, steps, seen = run(cs, "110101", 16)
    assert (i, data, steps, len(seen)) == (15, "", 1623, 24)
    assert run(cs, "1101", 16)[2] == 1105
    check_tiles()
    rng = Random(122)
    commands = halts = 0
    for _ in range(1000):
        data = "".join(rng.choice(("1", "01")) for _ in range(rng.randrange(24)))
        w = data
        # Select a safe schedule on the reference queue, then give the
        # resulting fixed program and the original data to the machine.
        program = []
        for _ in range(2 ** rng.randrange(1, 6)):
            op = "Q" if w.startswith("11") and rng.randrange(4) == 0 else "D"
            program.append(op)
            if w:
                w = command(op, w)
        i, out, steps, _ = run("".join(program), data, len(program))
        commands += i
        halts += steps is not None
        assert out == w
    print(f"all 24 entries, 4 copying schedules, {commands} commands, {halts} halts")


if __name__ == "__main__":
    main()
