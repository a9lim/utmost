"""Verify examples from T19Replay.lean in raw bits and on the TM."""

from itertools import product

from check_control import R, rawact, wire
from formula import execute, stream
from replay_cases import TOGGLE, SET, OPEN, CLOSE, FLAGS, RECORDS, REPLAY
from sweeps import DATA, OTHER, S, G, READ, MOVE


def protocol(commands, suffix=""):
    """Commands in execution order. 0 toggles, 1 sets the accumulator."""
    writer = "".join((TOGGLE, SET)[b] for b in commands)
    record = "".join(RECORDS[b] for b in reversed(commands))
    reader = OPEN + CLOSE
    x = R[3] + FLAGS[0] + suffix
    y = R[3] + record + FLAGS[0] + suffix
    assert rawact(writer, x) == y
    value = False
    for b in commands:
        value = True if b else not value
    z = rawact(reader, y)
    assert z.startswith(R[4 if value else 0])
    left = "111" + stream(wire(writer + reader))[::-1]
    first = (left + "11" + x, len(left) - 1)
    left = "111" + stream(wire(reader))[::-1]
    later = (left + "11" + y, len(left) - 1)
    return first, later, value


def run(conf):
    tape, pos = conf
    return execute(tape, len(tape) * 2000, head=pos)


def check():
    for length in range(7):
        for commands in product((0, 1), repeat=length):
            first, later, expected = protocol(commands, "1001011")
            assert run(first)[0] == run(later)[0] == expected
    print("127 instruction sequences checked on both sides of the write pass")
    for n in (0, 1, 2, 5, 10, 50):
        stages = []
        steps = []
        for b in (False, True):
            commands = ((0, 1) if b else (1, 0)) + (0, 0) * n
            first, later, expected = protocol(commands)
            assert expected == b
            assert len(first[0]) == len(later[0]) == 113 + 42 * n
            result, count = run(first)
            assert result == run(later)[0] == b
            steps.append(count)
            stages.append(later)
        (a, i), (b, j) = stages
        assert i == j
        k = i + 1 + 20 + 42 * n
        assert a[:k] == b[:k] and a[k + 45 :] == b[k + 45 :] and a != b
        print(n, "pairs, common right prefix", 20 + 42 * n, "steps", steps)
    assert rawact(MOVE, S) == S + G
    for n, u, x in product(range(41), (DATA, OTHER), ("", "1", "1001", "1001000110100")):
        assert rawact(READ, G * n + u + x) == S + G * n + x
    print("nine-bit record preserved in 328 tests")


if __name__ == "__main__":
    check()
