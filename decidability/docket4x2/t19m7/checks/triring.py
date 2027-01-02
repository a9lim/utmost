from triblocks import *

B = "0102"
S = "101010"
k = 1
U = "11ttt1"
r = "N"
P = "1102"


def trim(a, b=B):
    while a.endswith(b):
        a = a[: -len(b)]
    return a


def arm(a, Q=7):
    for j in range(Q):
        t, s, k0 = eat(a + B * j)
        if t != "H":
            return None
        if k0 == k and s.endswith(S):
            for m in range(Q):
                t1, y, l = eat(P + B * m, s[: -len(S)], r)
                if t1 == "N":
                    return None
                if t1 == "D":
                    if l:
                        continue
                    return trim(y)


def foot(c):
    t, p, l = feed(S, k, c)
    if t == r and p.startswith(P):
        return p[len(P) :], l


def branch(w, fn, M=14):
    v = [w]
    for j in range(M):
        w = fn(w)
        if w is None:
            break
        v.append(w)
        if w in v[:-1]:
            break
    return v


def base(w):
    x = foot(w)
    return x and (x[0])


def run(n, fn):
    best = 0
    counts = Counter()
    for a in words(n):
        if fn == arm and (a.startswith("2") or trim(a) != a):
            continue
        v = branch(a, fn)
        c = len(v)
        counts[c] += 1
        if c > best:
            print(fn.__name__, *v, flush=True)
            best = c
        if c >= 2 and v[-1] in v[:-1]:
            print("cycle", v)
            break
    print(counts)


if __name__ == "__main__":
    import sys

    for fn in (arm, base):
        run(int(sys.argv[1]), fn)


def trans(b):
    t, u, l = feed(S, k, b)
    if t != "H" or l != k or not u.endswith(S):
        return None
    y = u[: -len(S)]
    v, z, j = eat(P, y, r)
    if v != r or j or not z.startswith(P):
        return None
    return z[len(P) :]
