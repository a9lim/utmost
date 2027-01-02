"""Shared direct simulator and differential tests for the paired binary queues.

Use check_11x2.py or check_12x2.py to select a table. Physical digits are
used throughout. A program is stored as backward differences.
"""

from itertools import product
from random import Random


class Table:
    def __init__(self, spec, tokens, on_empty):
        self.tokens = tokens
        self.on_empty = on_empty
        self.moves = {
            (chr(65 + q), str(s)): (a, 1 if d == "R" else -1, t)
            for q, row in enumerate(spec.split("_"))
            for s, (a, d, t) in enumerate(zip(*[iter(row)] * 3))
            if a != "-"
        }
        assert len(self.moves) == 2 * len(spec.split("_")) - 1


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


def command(table, op, data):
    assert data and "00" not in data and data[-1] == "1"
    if op == "D":
        return data[1:]
    assert op == "Q" and data.startswith("11")
    return data[1:] + table.tokens[data.count("0") % 2]


def run(table, cs, data, limit):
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
        new = command(table, op, data) if data else ""
        should_halt = not data and op == table.on_empty
        for _ in range(6 * (2 * (len(cs) + i) + len(data) + 20)):
            assert 0 <= head < len(tape)
            key = state, tape[head]
            seen.add(key)
            steps += 1
            if key not in table.moves:
                assert should_halt
                return i, data, steps, seen
            tape[head], move, state = table.moves[key]
            head += move
            if state == "A" and head == limit + 2 - i:
                break
        else:
            raise AssertionError("exceeded the bound for one sweep")
        assert not should_halt
        data = new
        cs = cs[1:] + cs[0]
        if cs not in cache:
            cache[cs] = encode(cs)
        want = "0" + "11" * (i + 1) + cache[cs] + "0" + data
        assert "".join(tape[head : head + len(want)]) == want
        assert "1" not in tape[:head] and "1" not in tape[head + len(want) :]
    return limit, data, None, seen


def check_tiles(table, tiles, positions, first, last):
    def expand(ts):
        return "".join(table.tokens[int(c)] for c in ts)

    def read(raw, i):
        assert raw[i - 1 : i + 1] == "11"
        return raw[:i].count("0") % 2

    plain = tiles[0]
    data = expand(plain)
    assert len(data) == 128
    for (a, b), tile, tail in zip(product(range(2), repeat=2), tiles, last, strict=True):
        raw = expand(tile)
        assert len(raw) == 128
        assert [read(raw, i) for i in positions] == [a, a ^ 1, b, b ^ 1]
        taps = first + tail
        assert taps == sorted(set(taps))
        assert "".join(str(read(data, k) ^ (j % 2)) for j, k in enumerate(taps)) == plain + tile
        program = "".join("Q" if i in taps else "D" for i in range(1, 129))
        # Print two units from one plain unit, exercising two full periods.
        n, out, halt, _ = run(table, program, data * 2, 256)
        assert n == 256 and out == (data + raw) * 2 and halt is None


def randomized(table):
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
            if not w and table.on_empty == "Q" and rng.randrange(3) == 0:
                op = "Q"
            program.append(op)
            if w:
                w = command(table, op, w)
        i, out, steps, _ = run(table, "".join(program), data, len(program))
        commands += i
        halts += steps is not None
        assert out == w
    print(f"all {len(table.moves) + 1} entries, 4 copying schedules, {commands} commands, {halts} halts")
