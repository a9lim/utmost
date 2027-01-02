from triblocks import *

U = "11ttt1"
V = "t1010tt11t1"


def apply(r, z):
    t, x = r
    t, y, k = eat(x, z, t)
    if t == "H":
        return None
    return t, y


def in1(r):
    return r[0] == "N" and r[1].startswith("1")


def follow(r, Z, n):
    done = []
    for i in range(n):
        if not r:
            return done, "H"
        if in1(r):
            return done, "1"
        for j, w in enumerate(done):
            if r[0] == w[0] and r[1].startswith(w[1]):
                return done + [r], ("L", i - j)
        done.append(r)
        r = apply(r, Z)
    return done, "?"


def successive(m, Z):
    c = Counter()
    e = {}
    for x in words(m):
        for t in "DN":
            a, b = follow((t, x), Z, 15)
            c[b] += 1
            e.setdefault(b, a)
    print(Z, c)
    for k in e:
        if k not in ("1", "H"):
            print(k, [(t, x[:28]) for t, x in e[k]][:5])


if __name__ == "__main__":
    import sys

    for z in [U, V, U + V, V + U, U + V + U, U + U + V, U + V + V]:
        successive(int(sys.argv[1]), z)
