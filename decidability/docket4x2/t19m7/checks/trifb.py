"""Both ends of a T19/M7 re-entrant register."""

from tri_engine import *
from check_sister import jopen

L = word(U)
L2 = word(V)
K = word(S)


def A(w):
    v = effect(w, ("N", P))
    if v[0] == "H" and v[2] == 1:
        z = word(v[1]) + "1" + v[3]
        assert len(z) == len(w) + 8
        if z.startswith(K):
            return z[len(K) :]


def A2(w):
    z = last("N", P + "#", w)
    if z[1:3] == ("H", "@") and z[3].startswith(K):
        return z[3][len(K) :]


def short(w):
    while w.startswith(L):
        w = w[len(L) :]
    return w


def back1(w):
    v = effect(w, ("N", ""))
    if v[0] != "N" or not v[1].startswith(P):
        return
    u = feed(S, 1, v[1][len(P) :])
    if u[0] != "H":
        return
    k = u[2] + v[2]
    if k <= 0 or k % 2:
        return
    return "1" * (k - 1) + "00" + word(u[1])


def traverse(w, step, m=20):
    seen = {w}
    for j in range(m):
        w = step(w)
        if w is None:
            return
        yield w
        if w in seen:
            return
        seen.add(w)


def one(n=22):
    counts = Counter()
    e = {}
    for (t, x, k), p in graphk(("N", P), n):
        if t != "H" or k != 1:
            continue
        s = word(x) + "1"
        if s.startswith(K):
            v = s[len(K) :]
        elif K.startswith(s):
            p += K[len(s) :]
            v = ""
        else:
            continue
        assert A(p) == v == A2(p)
        v = short(v)
        # next state
        a = effect(v, ("N", P))
        if a[0] == "H":
            z = word(a[1]) + "1" + a[3]
            if a[2] == 1 and (z.startswith(K) or K.startswith(z)):
                b = "h"
            else:
                b = "x"
        elif a[2] > 1:
            b = "x"
        else:
            b = a[0] + str(a[2])
        counts[b] += 1
        e.setdefault(b, (p, v, a))
    print(counts)
    for b, z in e.items():
        print(b, *z)


def head(n):
    c = Counter()
    e = {}
    for y in words(n):
        v = feed(S, 1, y)
        if v[0] != "H":
            continue
        for d in range(1, 5):
            k = v[2] + d
            if k % 2:
                continue
            w = "1" * (k - 1) + "00" + word(v[1])
            a = effect(w, ("N", ""))
            lab = a[0] if a[0] != "N" or not a[1].startswith(P) else "+"
            if lab == "+":
                b = list(traverse(w, back1))
                lab = "+" + str(len(b))
            c[lab] += 1
            e.setdefault(lab, (y, d, w, a, b if lab.startswith("+") else ()))
    print(c)
    for l, z in e.items():
        print(l, *z)


if __name__ == "__main__":
    print(K, A(W))
    one(21)
    head(19)


def F(x, n=0):
    from tritwin import compute

    v = compute(S + jump(x))
    if v is None or v == "limit" or isinstance(v, list):
        return
    t, y = v
    if t == "N" and y.startswith(P):
        return y[len(P) :]


def prefix(p, maxm=60):
    n = 0
    while n <= maxm:
        z = effect(p, ("N", ""))
        if z[0] != "H":
            return p, n, z
        if z[2] == 0:
            return "halt"
        p = "1" * (z[2] - 1) + "00" + word(z[1]) + "1" + z[3]
        n += 1
    return "loop"


def foot(m):
    c = Counter()
    e = {}
    for x in words(m):
        if x.startswith(B):
            continue
        v = list(traverse(x, F))
        c[len(v)] += 1
        if len(v) not in e:
            e[len(v)] = [x] + v
    print(c)
    for l, z in sorted(e.items()):
        print(l, *z)
