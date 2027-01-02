from rowactivate import *
from iterate import J, leading
from check_sister import predict
from history import rawact

Q = "0T0T"
P0 = p(0, 0)


def prog(n):
    for i in range(1, 1 << (n + 1)):
        yield bin(i)[3:]


def eval19(t, x):
    for c in t:
        x = J(x) if c == "T" else "1" + x
        if x is None:
            return
    return x


def trans(t, x, fun):
    if not x:
        return "-"
    y = fun(t, x)
    if not y:
        return "!"
    if y.startswith(S):
        return "S"
    return "e" if leading(y) % 2 == 0 else "o"


def test(n=12):
    c = Counter()
    e = {}
    for s in prog(n):
        x = rawact(Q, s)
        if not x:
            continue
        for func in (rawact, eval19):
            u = tuple(trans(t + L + P0, x, func) for t in acts[:3])
            v = tuple(trans(t, x, func) for t in acts[:3])
            t = func == rawact, u
            c[t] += 1
            e.setdefault(t, (s, x, v))
    for t, j in c.most_common(24):
        print(t, j, e[t])


def distinguish(n=13):
    c = Counter()
    e = {}
    for s in prog(n):
        x = eval19(Q, s)
        if not x:
            continue
        v = tuple(trans(t + L + P0, x, eval19) for t in acts[:3])
        if len(set(v)) > 1:
            c[v] += 1
            e.setdefault(v, (s, x))
    print(c)
    for t, j in c.most_common(12):
        print(t, j, e[t])


if __name__ == "__main__":
    test(12)
    distinguish(12)
