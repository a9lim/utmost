"""Small direct checks for T19 and consistency of the large orbit and cycle logs."""

from collections import Counter
from pathlib import Path
import sys

from doubled import A, code
from iterate import J
from negwords import h, q
from check_joint import word
from tri_engine import last


def width(x):
    return 2 * len(x) + x.count("2")


def header(x):
    def unshift(t):
        if not t:
            return ""
        if t[0] == "2":
            return "1" + t[1:]
        if t.startswith("10"):
            return "2" + t[2:]
        assert t[0] == "1"
        return "0" + unshift(t[1:])

    def data(t):
        assert t
        if t[0] == "0":
            return header(t[1:]) + "1"
        z = unshift(t)
        assert q(z) == t
        return data(z) + "0"

    return data(x) + "1" if x else ""


def stack(x, n=5):
    for t in x:
        if t == "0":
            n = 4 * n - 3 if n % 2 else 2 * (A(n) or 0)
        else:
            n = A(2 * int(t) * n)
        if not n:
            return
    return n


def orbit(x):
    for k in range(1000):
        v = h(x)
        if not v:
            return k, "hit"
        if v[0] == "N":
            return k, "exit"
        x = v[1]
        if x.startswith("2"):
            return k, "trap"
    raise AssertionError("step bound")


def cases(m, s=""):
    yield s
    for d in "012":
        t = m - width(d)
        if t >= 0:
            yield from cases(t, s + d)


def check_word(x):
    l = width(x)
    w = header(x)
    assert len(w) == l + bool(x.strip("0"))
    assert word(w, False) == ("N", x)
    k, t = orbit(x)
    j = J(w)
    assert A(2 * code(w)) == (code(j) if j else None)
    assert bool(stack(x)) == (t == "hit") == bool(j)
    if t == "hit":
        assert len(j) == len(w) + 3 + k
    return k, t


def logs(file):
    rows = {}
    cycles = []
    for line in Path(file).read_text().splitlines():
        p = line.split()
        if p[0] == "width":
            cols = p
        elif p[0] == "cycle":
            cycles.append(p[1:])
        else:
            if len(p) < len(cols):
                assert cols[-1] == "witness"
                p.append("")
            n = int(p[0])
            assert n not in rows
            rows[n] = {
                name: (v if name == "witness" else int(v)) for name, v in zip(cols, p, strict=True)
            }
    return rows, cycles


def check(limit, probe):
    tab, co = logs(f"downall{limit}.log")
    ver, cv = logs(f"downverify{limit}.log")
    fst, cf = logs(f"downsteps{limit}.log")
    snd, cs = logs(f"downrec{limit}.log")
    all_widths = set(range(limit + 1))
    assert set(tab) == set(ver) == set(fst) == set(snd) == all_widths
    assert not co and not cv and cf == cs == [["3", "1", "2"]]
    num = Counter()
    for m in range(limit + 1):
        a, b = tab[m], fst[m]
        assert all(a[c] == v for c, v in ver[m].items())
        assert all(
            b[c] == snd[m][c] for c in ("width", "suspended", "viable", "tested", "flat", "cycles")
        )
        assert b["cycles"] == int(m == 3)
        num[m] = int(m == 0) + 2 * num[m - 2] + num[m - 3]
        assert a["hit"] + a["N"] + a["trap"] == num[m]
        for c in ["N", "trap"]:
            assert a[c] == a[c + "_roots"] + 2 * tab.get(m - 2, {}).get(c, 0) + tab.get(
                m - 3, {}
            ).get(c, 0)
        if num[m]:
            x = a["witness"]
            assert width(x) == m and check_word(x)[0] == a["max_D"]
    counts = Counter()
    candidates = Counter()
    observed = {}
    for x in cases(probe):
        k, t = check_word(x)
        m = width(x)
        counts[m, t] += 1
        # max_D covers the nodes actually visited. Pruned extensions
        # inherit their terminal prefix's depth at a different width.
        if x and observed[x[:-1]][1] != "hit":
            assert (k, t) == observed[x[:-1]]
        else:
            assert k <= tab[m]["max_D"]
            counts[m, t + "_roots"] += 1
        observed[x] = (k, t)
        if x and all(h(x[:j]) is None for j in range(len(x))):
            a = h(x)
            if a is None:
                candidates[m, "suspended"] += 1
            elif a[0] == "D" and (not a[1].startswith("2") or x == "2"):
                candidates[m, "viable"] += 1
        a = h(x)
        if a and a[0] == "D" and (not a[1].startswith("2") or x == "2") and width(a[1]) <= m:
            candidates[m, "tested"] += 1
            candidates[m, "flat"] += int(width(a[1]) == m)
    for m in range(probe + 1):
        for c, t in [("N", "exit"), ("trap", "trap"), ("hit", "hit")]:
            assert tab[m][c] == counts[m, t]
        assert tab[m]["N_roots"] == counts[m, "exit_roots"]
        assert tab[m]["trap_roots"] == counts[m, "trap_roots"]
        for c in ["suspended", "viable", "tested", "flat"]:
            assert fst[m][c] == candidates[m, c] + int(m == 0 and c == "suspended")
    print("Direct tests:", sum(counts.values()), "through width", probe)
    print("All four logs through width", limit)
    print("Cycle candidates:", sum(r["tested"] for r in fst.values()), "only the trit 2 repeats")
    print(
        "Hit / exit / leading 2:", *(sum(r[k] for r in tab.values()) for k in ("hit", "N", "trap"))
    )
    print("Total:", sum(num.values()))
    v = max(tab.values(), key=lambda z: z["max_D"])
    x = v["witness"]
    print("Max continuing steps:", v["max_D"], "on", x, "binary", header(x))
    for j in range(v["max_D"] + 1):
        print(j, x, h(x))
        if h(x):
            x = h(x)[1]


if __name__ == "__main__":
    check(*(map(int, sys.argv[1:]) if len(sys.argv) > 1 else (50, 23)))
