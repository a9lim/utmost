"""Small-step certificates for the trit interpreter."""

from tribit import *
from check_gold import encode as header
from negwords import B as Bc, decode
from tritwin import jump
from trireg import U, V

FOOT = ["022122", "0120000010", "0120000012"]


def word(z):
    return "".join({"0": "00", "1": "10", "t": "1"}[c] for c in z[::-1])


def start(x):
    return header(Bc(decode(P + x)) + 1)


def carry(x, b):
    if x == "#":
        return "@"
    if x.startswith("0"):
        return "1" + carry(x[1:], b)
    if "@" in x[:1]:
        return "@" + x
    if not x:
        return "1" if b else ""
    return ("2" if x.startswith("1") else "10") + x[1:]


def run(t, x, w, b=False, limit=12000):
    for j in range(limit):
        yield (j, t, x, w)
        if t == "H":
            if not x:
                t = "h"
                continue
            if x[0] in "#@":
                return
            if x[0] == "2":
                t, x = "D", "2" + carry(x[1:], b)
                continue
            x, w = x[1:], x[0] + "0" + w
        else:
            if not w:
                return
            d, w = w[0], w[1:]
            if t == "h":
                continue
            if d == "1":
                t, x = ("N", x) if t == "D" else ("D", "0" + x)
            elif t == "D":
                x = carry(x, b)
            else:
                t, w = "H", "1" + w
    raise RuntimeError("budget", t, x, w[:25])


def at(t, x, w, check, b=False):
    a = run(t, x, w, b)
    for z in a:
        if check(*z):
            return z
    raise RuntimeError(t, x, w, z)


def last(t, x, w, b=False):
    return list(run(t, x, w, b))[-1]


def sel(j, t, x, w):
    return t == "H" and x == S + "@"


def trunk():
    for g, v in [(B, Q), (G, R)]:
        print("write", g, last("N", P + "#", v))
        print("code", g, at("H", S + carry(g + "#", False), "", sel))
    j, t, x, l = at("N", P + "#", W, sel)
    print("read", j, t, x, l)
    print("end", last("N", P + "#", l))
    for z in (U, V, U + V + U):
        print("ctrl", word(z), last("N", P + "#", word(z)), last("N", "1#", word(z)))
    print("writer", last("D", "212210102#", "01000100"))
    for i, f in enumerate(FOOT):
        a = start(f)
        print("base", i, a, last("N", "#", a))
        for b in (False, True):
            for z in (U * 4, U + V + U):
                r = run("H", S + carry(f + ("1" if b else ""), b), word(z), b)
                for j, t, x, w in r:
                    if t == "h" or (b and t == "H" and x == "110102"):
                        break
                print(i, b, z == U * 4, j, t, x, len(w), w[:14])


if __name__ == "__main__":
    trunk()


def bits(w):
    return "[" + ",".join("I" if d == "1" else "O" for d in w) + "]"


def dat(w):
    return "[" + ",".join(w) + "]"
