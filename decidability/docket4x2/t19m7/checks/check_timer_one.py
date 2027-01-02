"""Cross-check the single M7 timer and the loss of the delay on unsafe starts."""

from collections import Counter
from itertools import product
from check_common import LONG
from check_sister import jopen, simulate
from check_tri_timer import observe
from doubled7 import B, mask


def lead(w):
    return w.find("0")


def reply(w, k):
    return jopen("1" * (2 * k + 1) + "001" + w)


def check(w, k):
    if lead(w) % 2 == 0:
        return "halt", None
    y = reply(w, k)
    if not y:
        return "sweep", None
    t = lead(y)
    assert t > 0
    if t % 2 or t == 2:
        return "halt", None
    return "more", y[3:]


def verify(w, bound, counts, table=True):
    n = 2 * mask(w)
    path = [w]
    tag = "more"
    when = None
    for j in range(2 * bound + 4):
        if table and j == 0:
            mode, _, visits = simulate(w)
            if mode != "drift":
                assert mode in ("halt", "sweep")
        if table and j < len(visits):
            assert path[j] == visits[j][1]
        y = jopen(path[-1])
        n = B(n)
        assert mask(y or "") == n
        if not y or y[0] == "0":
            tag = "sweep" if not y else "halt"
            when = j
            break
        path.append(y[1:])
    if table:
        if mode == "drift":
            assert tag == "more"
        elif len(visits) <= 2 * bound + 4:
            assert tag == mode and when == len(visits) - 1
    if tag == "halt" and when >= 2:
        for i in range(when + 8):
            assert observe(w, i).startswith("0") == (i == when + 1 or i >= when + 3)
    for k in range(bound + 1):
        m = 2 * k + 3
        v = check(w, k)
        if tag == "halt" and when <= m:
            expected = ("halt", None)
        elif tag == "sweep" and when < m:
            expected = ("sweep", None)
        else:
            expected = ("more", path[m])
        assert v == expected, (k, w, v, expected, when)
        counts[v[0]] += 1
    return when


def main():
    c = Counter()
    for j in range(16):
        for t in product("01", repeat=j):
            verify("".join(t), 8, c, table=(j <= 12))
    print(sum(c.values()), "tests on all words through length 15, with raw M7 through 12")
    print(dict(c))
    assert verify(LONG, 35, Counter()) == 19
    print("Raw 19-restart example")
    for k in range(5, 12):
        y = reply(LONG, k)
        print("budget", 2 * k + 3, "ones", lead(y), "decision", check(LONG, k)[0])
    for a in range(30):
        g = "1000010001" + "0" * (2 * a + 1) + "10"
        for end in ("", "0", "1110001"):
            for k in (0, 1, 6, 17, 50):
                assert check(g + end, k) == ("more", g + "1" * (2 * k + 3) + end)
    print("450 exact drift residuals through budget 103")
    assert not reply("0", 0) and check("0", 0)[0] == "halt"
    assert not jopen("10111" + "1010") and check("1010", 0)[0] == "halt"
    print("Exceptions at visits 0 and 1 checked")


if __name__ == "__main__":
    main()
