"""Fate of long timer inputs and pumping of a single inserted binary block."""

from collections import Counter
from itertools import product
from check_common import LONG
from check_sister import jopen, simulate
from check_timer_one import check, reply


def orbit(w, cap=32):
    path = [w]
    for _ in range(cap):
        y = jopen(w)
        if not y:
            return "sweep", path
        if y[0] == "0":
            return "halt", path
        w = y[1:]
        path.append(w)
    return "open", path


def test(w, counts, table):
    tag, path = orbit(w)
    j = len(path) - 1
    choices = []
    for i, x in enumerate(path):
        for d, y in enumerate(path[i + 1 :], 1):
            for r in range(len(x) + 1):
                if x[:r] != y[:r] or x[r:] != y[r + d :]:
                    continue
                u, z = x[:r], y[r : r + d]
                assert tag == "open", (path, i, d)
                assert orbit(u, d)[1][-1] == u + z
                assert orbit(u + "101", 2 * d)[1][-1] == u + z + z + "101"
                counts["certificates"] += 1
                choices.append((i, d, r))
    if tag == "open":
        assert any(i >= 3 and i % 2 and d % 2 == 0 for i, d, r in choices)
        counts["repeating"] += 1
    if not j and tag == "halt":
        counts["guard"] += 1
        return
    base = None
    ys = []
    for k in range(min(7 if j < 8 else 15, (len(path) + 1) // 2 + 4)):
        y = reply(w, k)
        ys.append(y)
        name, tr = orbit("1" * (2 * k + 1) + "001" + w, 3)
        if table and k in (0, 1, 3):
            mode, _, visits = simulate("1" * (2 * k + 1) + "001" + w, limit=3)
            if name == "open":
                assert mode in ("limit", "drift")
            else:
                assert name == mode and len(tr) == len(visits)
            counts["raw"] += 1
        if tag == "open":
            assert (name, len(tr)) == ("halt", 3)
            assert y == "111" + path[2 * k + 3]
        elif tag == "halt":
            if j <= 2 * k + 1:
                assert (name, len(tr)) == ("halt", 2)
            if j >= 2:
                assert bool(y and y.startswith("10")) == (2 * k + 2 == j + 1 or 2 * k + 2 >= j + 3)
        else:
            assert (not y) == (j <= 2 * k + 2)
        if y and y.startswith("10") and base is None:
            base = k
        if base is not None:
            assert tag == "halt"
            assert y == "10" + "01" * (k - base) + ys[base][2:]
            counts["alternating"] += 1
        if check(w, k)[0] == "more":
            assert check(w, k)[1] == path[2 * k + 3]
        counts["prefixed"] += 1


def main():
    c = Counter()
    for i in range(16):
        for x in product("01", repeat=i):
            test("".join(x), c, i <= 10)
    test(LONG, c, True)
    print("All words through length 15 and the 19-restart input", dict(c))
    for k in (7, 8, 9, 10, 11):
        y = reply(LONG, k)
        print("k", k, "reply", y[:16] + "...", "length", len(y))
    print("Raw trials use the M7 transition table through length 10 at k=0,1,3")


if __name__ == "__main__":
    main()
