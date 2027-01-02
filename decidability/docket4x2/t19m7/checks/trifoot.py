from tricylinder import *
from triring import *
from triinverse import back, pred
from triread import *


def rotate(n, r):
    for p in words(n, lo=1):
        for i in range(1, r + 1):
            t = pred("N", P + B * i + p)
            for u in t:
                if not u.startswith(S):
                    continue
                l = back(u[len(S) :])
                if l is not None and l.startswith(p):
                    v = l[len(p) :]
                    print("foot", p, i, v, flush=True)
                    yield p, i, v


def heads(r, n, w=20):
    aa = {}
    for (t, x, k), p in graphk(r, n):
        if t == "H" and k == 1 and x.endswith(S):
            tail = x[: -len(S)]
            t, y, d = eat(P, tail, "N")
            if t == "H" or d:
                continue
            u, b = turn((t, y))
            aa.setdefault((u, b), p)
    print("heads", len(aa), flush=True)
    for (u, b), p in aa.items():
        tail = trim(b)
        for (t, v), z in [((u, b), ""), *graphgen((u, b), min(w, len(p) // 2 + 4), 4000)]:
            if t == "N" and v.startswith(P) and trim(v) == P:
                print("read", p, z, len(p + z), (u, b), v)
                return p + z


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "head":
        heads(("N", P), *map(int, sys.argv[2:]))
    else:
        for i, x in enumerate(rotate(*map(int, sys.argv[1:]))):
            if i >= 3:
                break


def pre(t, w):
    if t == "N":
        yield "D", w, "1"
        for v in pred("D", w):
            yield "N", v, "0"
    else:
        v = back(w)
        if v is not None:
            yield "D", v, "0"
        if w.startswith("0"):
            yield "N", w[1:], "1"
            for v in pred("N", w[1:]):
                yield "N", v, "0"


def tree(r, n):
    t = {r: ""}
    q = [r]
    for v in q:
        if len(t[v]) >= n:
            continue
        for a, b, d in pre(*v):
            if (a, b) not in t:
                t[(a, b)] = d + t[v]
                q.append((a, b))
    return t


def seek(s, n, M):
    h = {}
    for i in range(2, M + 1):
        a = tree(("N", P + B * i), 9 * i - 10)
        h.update(a)
        print(i, len(a), flush=True)
    for (t, x, k), p in graphk(s, n):
        if t == "H" and k == 1 and x.endswith(S):
            tail = x[: -len(S)]
            t, y, d = eat(P, tail, "N")
            if t == "H" or d:
                continue
            u, b = turn((t, y))
            z = h.get((u, b))
            if z is not None:
                print("read", p, z, len(p + z), (u, b), flush=True)
                return p + z
