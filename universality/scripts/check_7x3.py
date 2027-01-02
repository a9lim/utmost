"""Run the (7,3) table against the queue and check the compiler's four tiles.

From the repository root, run python3 universality/scripts/check_7x3.py.
The simple simulator uses a bounded number of steps for each command.
"""

from itertools import accumulate, product
from operator import xor
from random import Random

SPEC = "1RC1RA1RB_2RD2RB2RA_1LF0RB0RB_1RC0LG0LG_---1LE2LF_0LG2LE1LF_0RA1LG2LG"
TABLE = {
    (q, s): (int(a), 1 if d == "R" else -1, t)
    for q, row in zip("ABCDEFG", SPEC.split("_"))
    for s, (a, d, t) in enumerate(zip(*[iter(row)] * 3))
    if a != "-"
}
TOKENS = ((1, 1, 0), (1, 0))


def encode(cs):
    """A divide-and-conquer form of the backwards difference register."""
    n = len(cs) // 2
    if not n:
        return cs
    return encode(tuple(map(xor, cs[:n], cs[n:]))) + encode(cs[n:])


def run(cs, data, limit):
    assert cs and len(cs) & (len(cs) - 1) == 0
    reg = encode(cs)
    # Index zero is the blank to the left of the initial register.
    tape = [0] + [1 + x for x in reg] + [0] + [1 + x for x in data]
    tape.extend([0] * (3 * limit + 6))
    head, state, steps = 1, "A", 0
    seen = set()
    for i in range(limit):
        op = cs[i % len(cs)]
        reg = tuple(accumulate(reg, xor, initial=0))
        assert reg[-1] == op
        for _ in range(4 * (len(reg) + len(data) + 5)):
            assert 0 <= head < len(tape)
            key = state, tape[head]
            seen.add(key)
            steps += 1
            if key == ("E", 0):
                assert not data
                return i, steps, seen
            tape[head], move, state = TABLE[key]
            head += move
            if (state, head) == ("A", 1):
                break
        else:
            raise AssertionError("exceeded the bound for one sweep")
        assert data
        data = data[1:]
        if not op:
            data += TOKENS[sum(data) % 2]
        want = [0] + [x + 1 for x in reg] + [0] + [x + 1 for x in data]
        assert tape[: len(want)] == want and not any(tape[len(want) :])
    return limit, None, seen


def check_tiles():
    plain = "TSSTSSTTTTTT"
    first = [0, 1, 2, 3, 4, 6, 7, 9, 10, 13, 14, 16]
    cases = [
        (plain,          [17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 31]),
        ("TSSTTTTTSSTT", [17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 31]),
        ("TTTSSTSSTTTT", [17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31]),
        ("TTTSSTTTSSTT", [17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31]),
    ]

    def prefixes(tile):
        raw = [b for c in tile for b in TOKENS[c == "S"]]
        assert len(raw) == 32 and sum(raw) % 2 == 0
        return list(accumulate(raw, xor, initial=0))

    seed = prefixes(plain)
    for (a, b), (tile, last) in zip(product(range(2), repeat=2), cases):
        p = prefixes(tile)
        assert [p[i] for i in (7, 5, 23, 18)] == [a, a ^ 1, b, b ^ 1]
        taps = first + last
        assert taps == sorted(set(taps))
        # Taps are local offsets inside a tile, including its left edge.
        parity = [0] + [seed[i] for i in taps]
        assert "".join("TS"[x ^ y] for x, y in zip(parity, parity[1:])) == plain + tile


def main():
    check_tiles()
    for cs, data, total in [("0111", "10", 194), ("00111101", "0", 196)]:
        _, steps, seen = run(tuple(map(int, cs)), tuple(map(int, data)), 20)
        assert steps == total and len(seen) == 21
    random = Random(73)
    halted = commands = 0
    for _ in range(1000):
        cs = tuple(random.randrange(2) for _ in range(1 << random.randrange(6)))
        data = tuple(random.randrange(2) for _ in range(random.randrange(17)))
        count, steps, _ = run(cs, data, 100)
        commands += count
        halted += steps is not None
    print("Both examples visit all 21 entries. All four tile schedules pass.")
    print(f"1000 runs, {halted} halts, {commands} completed queue commands.")


if __name__ == "__main__":
    main()
