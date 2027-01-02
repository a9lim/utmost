"""Normalize the unbounded suffix last. A pending call is H(q^k(suffix))."""

from negwords import q, h, graph
from functools import lru_cache


def eat(x, stack="", tag="H", k=0, mode="trace", cap=20000):
    def push(x):
        nonlocal k
        if not x.strip("0"):
            k += 1
        return q(x)

    cost = 0
    while cost < cap:
        cost += 1
        if tag == "H":
            j = x.find("2")
            if j < 0:
                return "H", stack + x, k
            stack += x[:j]
            x = "2" + push(x[j + 1 :])
            tag = "D"
            continue
        if not stack:
            return tag, x, k
        a, stack = stack[-1], stack[:-1]
        if a == "t":
            if tag == "D":
                tag = "N"
            else:
                tag = "D"
                x = "0" + x
        elif a == "0":
            if tag == "D":
                x = push(push(x))
            else:
                x = "1" + x
                tag = "H"
        elif a == "1":
            if tag == "D":
                tag = "H"
                stack += "t"
            else:
                tag = "D"
                x = "1" + push(x)
        else:
            raise ValueError(a)
    raise RuntimeError("budget", stack[-25:], x[:25])


def moves(w, cap=100):
    y = w
    z = []
    added = 0
    for _ in range(cap):
        t, x, k = eat(y)
        added += k
        z.append((t, x, added))
        if t != "D" or x.startswith("2"):
            break
        y = x
    return z


def nextsym(s, k, d):
    l = 0
    for i in range(k):
        if not d.strip("0"):
            l += 1
        d = q(d)
    return nextsym_aux(s, d, l)


def nextsym_aux(s, x, l):
    t, x, k = eat(x, s)
    z = [(t, x, l + k)]
    if t == "D" and not x.startswith("2"):
        for t, y, b in moves(x):
            z.append((t, y, l + k + b))
    return z


def normalize(w, show=False):
    a = 1
    s = ""
    k = 0
    t = "H"
    for i, d in enumerate(w):
        z = nextsym(s, k, d)
        a += len(z) - 1
        t, s, k = z[-1]
        if show:
            print(i + 1, d, a, t, s, k)
        if t != "H":
            return a, t, s, k, i + 1
    return a, t, s, k, len(w)


if __name__ == "__main__":
    from check_joint import TEN

    for w in ["1122011210020111202001212122", TEN]:
        print(normalize(w, True))
