"""Cross-check compiled underflow calls, including nested calls.

Pass a main program and slash-separated subroutines, e.g.
python3 check_handlers.py '---/-+/++' --tape
"""

import sys
from collections import Counter
from itertools import product

from check_counter import INC, DEC, S, U, P, wire, stream, J, physical, trial


def code(p):
    return "".join(INC if b == "+" else DEC for b in p)


def form(q):
    assert P[0].endswith("T0")
    return "1" + wire(code(q) + P[0][:-2]) + "01" + U


def encode(hs):
    return "".join(map(form, hs)) + "1"


def execute(p, hs):
    todo = list(reversed(p))
    copies = iter(hs)
    n = 0
    while todo:
        b = todo.pop()
        if b == "+":
            n += 1
        elif n > 0:
            n -= 1
        else:
            q = next(copies, None)
            if q is None:
                return False
            todo.extend(reversed(q))
    return True


def need(p, d):
    for b in reversed(p):
        d = max(d - 1, 0) if b == "+" else d + 1
    return d


def check(p, hs):
    d = need(p, 0)
    for h in hs:
        if not d:
            break
        d = need(h, d - 1)
    return d == 0


def example(p, hs):
    r = encode(hs)
    expected = check(p, hs)
    assert execute(p, hs) == expected
    return trial(code(p), S + r, U + r, expected)


def test():
    count = Counter()
    for i in range(7):
        for puzzle in product("+-/", repeat=i):
            if puzzle.count("/") > 2:
                continue
            p, *hs = "".join(puzzle).split("/")
            tag, _ = example(p, hs)
            count[tag] += 1
        J.cache_clear()
    print("through six symbols, at most two subroutines", dict(count), flush=True)
    for p, hs in [
        ("---", ["-+", "++"]),
        ("---", ["-+"]),
        ("-", ["-"] * 10 + [""]),
        ("----", ["-+"] * 8 + ["++"]),
        ("----", ["-+"] * 8),
    ]:
        print(p, hs, example(p, hs))


def run(src, show_tape):
    src = src.replace("−", "-").replace(" ", "")
    if set(src) - set("+-/"):
        raise SystemExit("Use plus and minus, separating programs by /")
    p, *hs = src.split("/")
    a = code(p)
    r = encode(hs)
    left = "111" + stream(wire(a))[::-1]
    right = "11" + S + r
    w = "1" + wire(a) + "01" + U + r
    if show_tape:
        print("T19", left[:-1] + "[" + left[-1] + "]" + right)
        print("J  ", w)
    d = 0
    for i, t in enumerate([p, *hs]):
        d = need(t, d - (i > 0))
        print("main" if i == 0 else f"subroutine {i}", t or "ε", "needs", d)
        if not d:
            break
    ans = d == 0
    assert execute(p, hs) == check(p, hs) == ans
    print(f"J on {len(w)} bits", "returns a word" if ans else "has no word result")
    print(
        f"T19 in A on {len(left) + len(right)} bits, head at index {len(left) - 1},",
        "halts" if ans else "does not halt",
    )
    try:
        tag, steps = physical(a, S + r)
    except RuntimeError as err:
        print(f"Independent transition check {err}")
        return
    assert (tag == "halt") == ans
    print("Independent transition check reached", tag, "after", steps, "steps")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        test()
    elif len(sys.argv) == 2 and sys.argv[1] in ("-h", "--help"):
        print(__doc__)
    elif len(sys.argv) == 2 or sys.argv[2:] == ["--tape"]:
        run(sys.argv[1], "--tape" in sys.argv)
    else:
        raise SystemExit(__doc__)
