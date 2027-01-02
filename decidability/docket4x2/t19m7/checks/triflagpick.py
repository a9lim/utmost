from tri_engine import *
from check_joint import word as execute
from check_sister import jopen, predict
from collections import defaultdict, Counter
import sys


def states(x, d, b):
    for j, t, y, w in run(
        "H", S + carry(x + ("1" if b else ""), b), word((U + V + U) if d else U * 4), b
    ):
        if t == "h":
            return j, "h", "", w
        if b and t == "H" and y.endswith("10102") and y[:-5].rstrip("0") == "1":
            return j, "l", y, w
    if t == "N" and y.startswith("1"):
        return j, "n", y[1:], ""
    return j, "?", y, w


def chars(p):
    for z in open(p):
        a, x, *u = z.split()
        if u:
            continue
        d = a == "one"
        h = start(x)
        vals = [states(x, q, b) for b in (False, True) for q in (0, 1)]
        if vals[1 - d][1] != "n" or vals[3 - d][1] != "n" or vals[d][1] != "h":
            continue
        if vals[2 + d][1] == "?":
            continue
        k = vals[2 + d][1]
        yield int(d), k, x, h, vals


def candidates(p):
    a = defaultdict(list)
    for d, k, x, h, vs in chars(p):
        a[d, k].append((h, x, max(t[0] for t in vs)))
    return a


def delta(u, v):
    return sum(i != j for i, j in zip(u, v))


def pick(p):
    a = candidates(p)
    for key, v in a.items():
        print(key, len(v), min(v, key=lambda t: t[2]))
    for d in (0, 1):
        cand = []
        for h, x, c in a[d, "n"]:
            e, f = [min(a[d, k], key=lambda t: (delta(t[0], h), t[2])) for k in "hl"]
            s = delta(h, e[0]) + delta(h, f[0]) + delta(e[0], f[0])
            cand.append((s, c + e[2] + f[2], [(h, x, c), e, f]))
        if cand:
            print(d, min(cand))


if __name__ == "__main__":
    pick(sys.argv[1])
CHOSEN = [
    ["000010000100101", "000010000100100", "000010000100000"],
    ["1222001112000", "1222001111200", "122202022100"],
]
if __name__ == "__main__" and len(sys.argv) > 2:
    for d, cs in enumerate(CHOSEN):
        for x in cs:
            p = start(x)
            w = p + [Q * 4, R][d] + Q + W + "1"
            y = jopen(w)
            print(
                d,
                x,
                p,
                len(y) - len(y.lstrip("1")),
                predict(w)[0],
                [
                    (j, t, v[:12])
                    for a in range(2)
                    for b in (False, True)
                    for j, t, v, w in [states(x, a, b)]
                ],
            )
