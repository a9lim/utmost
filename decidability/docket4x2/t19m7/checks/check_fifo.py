"""Compile a T19 Boolean queue and inspect its execution.

    python3 check_fifo.py +10 +0F .01 .01 .01
    python3 check_fifo.py +10 +0F .01 .01 .01 .00 +11 --tape

Each two-character function gives the outputs on 0 and 1.
F enters immediate mode. Use +ab for add or .ab for tick.
Start on bit 0 with a one-entry identity queue.
"""

from itertools import product
from random import Random
import sys

from fifo import (
    S,
    Q,
    D,
    GAMMA,
    term,
    tags,
    writer,
    stored,
    ops,
    check,
    wire,
    stream,
    J,
    R,
    rawact,
    physical,
)

CLOSE = "TT00T00000TT0T0"
START = "0", "01"
SEEDS = {
    "0": "11110000100010",
    "1": "100100000100000100",
    "F": "1001000101000101000100",
    "queue": "101101000011100",
}
CMDS = tuple(c + o for c in "+." for o in ops)


def next_state(state, cmd):
    v, *queue = state
    op = cmd[1:]
    if cmd[0] == "+":
        if queue:
            return (v, *queue, op)
        if v == "F":
            return ("F",)
        return v, op
    if not queue:
        return (op[int(v != "0")],)
    y = queue[0][int(v)]
    if y == "F":
        return ("F",)
    return (y, *queue[1:], op)


def forecast(state):
    v, *queue = state
    if not queue:
        return 0, v
    for i, op in enumerate(queue):
        v = op[int(v)]
        if v == "F":
            return i + 1, "F"
    return len(queue), v


def update(state, cmd):
    n, v = state
    op = cmd[1:]
    if n == 0:
        if cmd[0] == ".":
            return 0, op[int(v != "0")]
        if v == "F":
            return 0, "F"
        return 1, op[int(v)]
    if v == "F":
        return n - (cmd[0] == "."), "F"
    return n + (cmd[0] == "+"), op[int(v)]


def bits(state, seed=False):
    v, *queue = state
    if not queue:
        return SEEDS[v] if seed else tags[v]
    return (SEEDS["queue"] if seed else S) + GAMMA.join(map(stored, reversed(queue))) + term[v]


def step(cmd):
    return (Q if cmd[0] == "+" else D) + writer(cmd[1:])


def encode(cmds):
    return "".join(map(step, cmds))


def packed(state, cmds, suffix=""):
    assert CLOSE.endswith("T0")
    return "1" + wire("0" + encode(cmds) + CLOSE[:-2]) + "01" + bits(state, True) + suffix


def describe(s):
    v, *queue = s
    return f"queue {' '.join(queue)} with bit {v}" if queue else f"immediate {v}"


def run(state, cmds, suffix="", verbose=False, show=False, full=True):
    cur = state
    f = forecast(cur)
    y = bits(cur) + suffix
    if verbose:
        print("start", describe(cur))
    for c in cmds:
        y = rawact(step(c), y)
        cur = next_state(cur, c)
        f = update(f, c)
        assert f == forecast(cur)
        assert y is not None and y.startswith(bits(cur)), (state, cmds, c, cur, str(y)[:60])
        if verbose:
            print(" ", c, describe(cur))
    expected = len(cur) == 1
    s = encode(cmds) + CLOSE
    data = bits(state) + suffix
    left = "111" + stream(wire(s))[::-1]
    w = packed(state, cmds, suffix)
    if verbose:
        print("Prediction", "halt" if expected else "escape left")
        print("T19 in A on", len(left) + 2 + len(data), "bits. J input has", len(w), "bits.")
    if show:
        print("T19", left[:-1] + "[" + left[-1] + "]11" + data)
        print("J  ", w)
    if full:
        tag, n = physical(s, data)
        assert tag == ("halt" if expected else "left"), (state, cmds, tag)
        if verbose:
            print("T19 reached", tag, "after", n, "steps")
        out = J(w)
        assert out and out.startswith(R[4] if expected else R[0])
        if verbose:
            print("J returned", out[:18] + "…", "with fifth bit", out[4])
        J.cache_clear()
    return expected


def test():
    check()
    m = 0
    for state in [(b, q) for b in "01" for q in ops] + [(v,) for v in "F01"]:
        for c in CMDS:
            run(state, [c])
            m += 1
    print(m, "single commands checked on the actual TM and J", flush=True)
    r = Random(1701)
    for i in range(120):
        st = (r.choice("01"), *r.choices(list(ops), k=r.randrange(1, 5)))
        cs = r.choices(CMDS, k=r.randrange(1, 8))
        run(st, cs, "01110110011", full=i < 20)
    print("120 longer sequences checked at every command, including 20 raw TM and J checks")


def main(args):
    if not args:
        return test()
    show = "--tape" in args
    cmds = [c.upper() for c in args if c != "--tape"]
    if any(c not in CMDS for c in cmds):
        raise SystemExit(__doc__)
    try:
        run(START, cmds, verbose=True, show=show)
    except RuntimeError as err:
        print("Independent simulation limit reached", err)


if __name__ == "__main__":
    main(sys.argv[1:])
