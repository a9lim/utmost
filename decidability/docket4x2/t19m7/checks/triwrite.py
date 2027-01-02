from triforce import *
from tripending import *
from triblocks import *
import sys


def graphgen(r, n, w=(), cap=100000):
    m = {r: ""}
    for i in range(1, n + 1):
        more = {}
        for u, a in m.items():
            for d in "01":
                v = effect(d, u)
                if v[0] == "H" or v[2]:
                    continue
                q = v[:2]
                if q not in more:
                    more[q] = a + d
                yield q, a + d
        m = more
        if not m or len(m) > cap:
            print("size", i, len(m))
            return


def writes(r, n, cap=100000):
    t, p = r
    c = Counter()
    e = {}
    for (a, y), w in graphgen(r, n, cap=cap):
        if a == t and y.startswith(p):
            x = y[len(p) :]
            c[len(w)] += 1
            if len(e) < 35 and x not in e:
                e[x] = w
    print(c)
    for x, w in e.items():
        print(w, x)


def code(x):
    return "".join(a + "0" for a in x[::-1])


if __name__ == "__main__":
    writes((sys.argv[1][0], sys.argv[1][1:]), int(sys.argv[2]))
