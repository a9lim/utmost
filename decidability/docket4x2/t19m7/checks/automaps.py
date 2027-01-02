"""Finite-control search. Code reads left to right, 0 prepends a zero."""

from phases import *

C = "T0"
D = "00TT0T0TT000TT0T0"
Q = [
    "000001000110011111",
    "0010001100110",
    "0100011001100110",
    "000100011001100111",
    "000010001100110",
    "010000011001100110",
    "00010110011001100",
]


def separate(ww):
    t = sorted(ww)
    return not any(x.startswith(y) for y, x in zip(t, t[1:]))


def all_perm(a, depth=25, width=45, cap=180000):
    old = {}
    z = {tuple(a): ""}
    maps = {}
    for i in range(depth + 1):
        next = {}
        for ww, p in z.items():
            f = getmap(a, ww)
            if f not in maps and f is not None:
                maps[f] = p
                if len(set(f)) == len(a) and f != tuple((f[0] + j) % len(f) for j in range(len(f))):
                    print("permutation", f, p, flush=True)
                    return maps
            for b in "0T":
                w = tuple(act(b, x) for x in ww)
                if None in w:
                    continue
                h = tuple(x[:width] for x in w)
                if h in old:
                    continue
                if not separate(h):
                    continue
                old[h] = p + b
                next[h] = p + b
        z = next
        if not z or len(old) > cap:
            break
    print(i, len(old), len(maps))
    return maps


def generate(a, gens, n):
    start = tuple(range(n))
    got = {start: ""}
    z = [start]
    for g in z:
        for i, f in enumerate(gens):
            h = tuple(f[j] for j in g)
            if h in got:
                continue
            got[h] = got[g] + chr(67 + i)
            z.append(h)
    return {f: p for f, p in got.items() if max(f) < n}


def check():
    gens = [getmap(Q, [act(p, x) for x in Q]) for p in (C, D)]
    print(gens)
    for p, g in zip((C, D), gens):
        print("program", p)
        for i, w in enumerate(Q):
            o = act(p, w)
            print(i, "to", g[i], "insert", o[len(Q[g[i]]) :])
    m = generate(Q, gens, 6)
    print(len(m), 6**6, max(map(len, m.values())))
    for f in [(1, 2, 3, 4, 5, 0), (1, 0, 2, 3, 4, 5), (0, 0, 2, 3, 4, 5)]:
        print(f, m[f])
    print(
        "shortest",
        min(
            (len(p), p, f)
            for f, p in m.items()
            if f[0] != f[1] and sum(i != v for i, v in enumerate(f)) == 2 and len(set(f)) == 6
        ),
    )
    print(
        "rank5",
        min(
            (len(p), p, f)
            for f, p in m.items()
            if len(set(f)) == 5 and sum(i != v for i, v in enumerate(f)) == 1
        ),
    )


if __name__ == "__main__":
    check()
    print(all_perm(Q, 32, 28))


def raw_prefix(w):
    from difference import und

    return und(w + str(1 - w.count("1") % 2))[1:]


R = list(map(raw_prefix, Q))


@lru_cache(120000)
def jopen(w):
    i = w.find("0")
    if i < 0:
        return
    if i % 2 == 0:
        return "0" * (i + 2) + "1" + w[i + 1 :]
    j = w.find("1", i)
    if j < 0:
        return
    a = jopen(w[j + 1 :])
    if a is None:
        return
    a = "1" * (j - i - 1) + a
    for _ in range((i + 1) // 2):
        a = jopen(a)
        if a is None:
            return
    return "1" + a


def rawact(p, w):
    for i in p:
        w = "1" + w if i == "0" else jopen(w)
        if w is None:
            return
    return w


def rawcheck():
    for p in (C, D):
        out = [rawact(p, x) for x in R]
        print(p, R, out, getmap(R, out))
        for j, y in enumerate(out):
            assert y == raw_prefix(act(p, Q[j]))
