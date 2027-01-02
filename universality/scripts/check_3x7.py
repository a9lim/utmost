"""Differential check of the (3,7) parity queue, including both empty cases."""

from random import Random

SPEC = "4RB3RA4RB2LB1LA6RC5LA_2LC4RB3RA1LB2LA6RB5LA_---5LA5LA---1LA6RC---"
TABLE = {
    (q, s): (int(a), 1 if d == "R" else -1, t)
    for q, row in zip("ABC", SPEC.split("_"))
    for s, (a, d, t) in enumerate(zip(*[iter(row)] * 3))
    if a != "-"
}


def encode(cs, data, prefix=0, gap=1):
    """Tape to the right of the head. True commands delete, false ones sample."""
    assert cs and sum(cs) % 2 == 0
    payload = data[1:] + [1] if data else []
    return (
        [1] * prefix
        + [5]
        + [x + 1 for x in cs[1:]]
        + [5] * gap
        + [x + 1 for x in payload]
    )


def run(cs, data, limit):
    tape = dict(enumerate(encode(cs, data), 1))
    seen = set()
    head, state, steps, gap = 0, "A", 0, 1
    for i in range(limit):
        for _ in range(4 * (len(tape) + 5)):
            key = state, tape.get(head, 0)
            steps += 1
            seen.add(key)
            if key not in TABLE:
                assert not data and key == ("C", 0 if cs[0] else 6)
                return i, steps, seen
            tape[head], move, state = TABLE[key]
            head += move
            if (state, head) == ("A", -i - 1):
                break
        else:
            raise AssertionError("exceeded the bound for one sweep")
        assert data
        data = data[1:]
        if cs[0]:
            gap += 1
        else:
            data += [1, 0] if sum(data) % 2 else [1, 1, 0]
        cs = cs[1:] + cs[:1]
        assert min(tape) == head + 1
        assert [tape[j] for j in range(head + 1, max(tape) + 1)] == encode(cs, data, i + 1, gap)
    return limit, None, seen


def main():
    for cs, total in [([0, 1, 1, 1, 1], 97), ([0, 1, 1, 1, 0, 1], 107)]:
        _, steps, seen = run(cs, [0], 10)
        assert steps == total and TABLE.keys() <= seen
    random = Random(37)
    halted = commands = 0
    for _ in range(1000):
        cs = [random.randrange(2) for _ in range(random.randrange(21))]
        cs.append(sum(cs) % 2)
        data = [random.randrange(2) for _ in range(random.randrange(18))]
        count, steps, _ = run(cs, data, 100)
        commands += count
        halted += steps is not None
    print("Both empty cases halt. Each example exercises all 18 moves.")
    print(f"1000 runs, {halted} halts, {commands} completed queue commands.")


if __name__ == "__main__":
    main()
