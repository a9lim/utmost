from negfib import *
from collections import Counter

A = lambda n: z(n + 1)
B = lambda n: A(n) + n + 1
Q = lambda n: A(n) - 1
S = lambda n: B(n) - 1
N = lambda n: A(B(n))
D = lambda n: B(n) + 1
R = lambda n: Q(B(n))
G = lambda n: z(f(n))


def isB(n):
    return z(n + 1) == z(n) + 1


def unB(n):
    return 2 * n - z(n) - 1


def encode(n):
    w = ""
    while n:
        if isB(n):
            w += "1"
            n = unB(n)
        elif isB(n + 1):
            w += "0"
            n = unB(n + 1)
        else:
            w += "2"
            n = unB(z(n) - n + 1)
    return w


def decode(w):
    n = 0
    for i in w[::-1]:
        n = [S, B, R][int(i)](n)
    return n


def q(w):
    n = len(w) - len(w.lstrip("0"))
    return "1" * n + (("2" if w[n] == "1" else "10") + w[n + 1 :] if n < len(w) else "")


def turn(v):
    if v:
        t, x = v
        return ("N", x) if t == "D" else ("D", "0" + x)


@lru_cache(maxsize=60000)
def h(w):
    if not w:
        return
    i, u = w[0], w[1:]
    if i == "2":
        return "D", "2" + q(u)
    y = h(u)
    if not y:
        return
    t, x = y
    if i == "1":
        if t == "N":
            return "D", "1" + q(x)
        return turn(h(x))
    if t == "D":
        return "D", q(q(x))
    return h("1" + x)


def graph(w, k=65):
    a = []
    for j in range(k):
        a.append(w)
        if w.startswith("2"):
            return "trap", a
        y = h(w)
        if not y:
            return "hit", a
        t, x = y
        if t == "N":
            return "exit", a
        w = x
    return "unknown", a


if __name__ == "__main__":
    for n in range(120000):
        w = encode(n)
        assert decode(w) == n
        assert decode(q(w)) == Q(n)
        y = h(w)
        k = f(N(n))
        if not y:
            assert not k
        else:
            assert k == (N if y[0] == "N" else D)(decode(y[1])), (n, w, k, y)
    print("ok")
    from itertools import product

    for i in range(6):
        for v in product("012", repeat=i):
            w = "".join(v) + "2"
            print(w, h(w), graph(w))
