from triwrite import *

P = "1102"
B = "0102"
S = "101010"
C = "11011221"


def graphk(r, n, cap=180000):
    m = {(*r, 0): ""}
    for i in range(1, n + 1):
        more = {}
        for (t, x, k), a in m.items():
            for d in "01":
                v = effect(d, (t, x))
                j = v[2] + k
                if j > 1:
                    continue
                q = (*v[:2], j)
                if v[0] != "H" and q not in more:
                    more[q] = a + d
                yield q, a + d
        m = more
        if not m or len(m) > cap:
            print("size", i, len(m))
            return


def read1(r, n):
    e = Counter()
    c = Counter()
    for (t, x, k), w in graphk(r, n):
        if t == "H" and k == 1 and x.endswith(S):
            tail = x[: -len(S)]
            t, y, d = eat(P, tail, "N")
            e[t] += 1
            if t == "H":
                continue
            u, b = turn((t, y))
            z = (u, b, d)
            c[z] += 1
            if c[z] == 1 and len(c) <= 30:
                print(w, tail, *z)
    print(e, len(c))


if __name__ == "__main__":
    read1((sys.argv[1][0], sys.argv[1][1:]), int(sys.argv[2]))
