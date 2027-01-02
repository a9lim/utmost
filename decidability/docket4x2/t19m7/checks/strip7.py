from check_sister import TABLE, flip
from collections import defaultdict, Counter


def packed(v):
    return "".join(
        "ABCDEF"["ABC".index(a) * 2 + "cd".index(b)] for a, b in zip(v[::2], v[1::2])
    ) + (v[-1].lower() if len(v) % 2 else "")


def excursion(s, fuel=50000, verbose=False, q=0, limit=0):
    a = defaultdict(int, enumerate(map(int, s)))
    h = 0
    d = defaultdict(list)
    d[h].append("ABC"[q])

    def finish(tag, k):
        return (
            tag,
            k,
            {i: packed(u) for i, u in d.items()},
            "".join(str(a.get(i, 0)) for i in range(max(a) + 1)),
        )

    for k in range(fuel):
        if verbose:
            print(
                k,
                "ABC"[q] if q != 3 else "D",
                h,
                "".join(
                    ("[" + str(a[i]) + "]") if i == h else str(a[i]) for i in range(max(a) + 1)
                ),
            )
        t = TABLE[q][a[h]]
        if t == None:
            return finish("halt", k + 1)
        b, m, q = t
        a[h] = b
        h -= m
        d[h if m == -1 else h + 1].append("ABC"[q] if m == -1 else "cd"[q - 2])
        if h < 0:
            return finish("cd"[q - 2], k + 1)
        if limit and h > limit:
            return finish("deep", k + 1)
    return finish("fuel", fuel)


if __name__ == "__main__":
    from itertools import product

    for s in ("10101011", "101010111", "1010101101110", "10101011101110", "10101011010110"):
        print(s, excursion(s, limit=32))
    for k in range(1, 8):
        a = []
        for i in range(1, 12):
            for p in product("01", repeat=i):
                w = "10" * k + "".join(p)
                z, n, d, x = excursion(w, limit=len(w) + 32, fuel=5000)
                a.append((n, z, w, d, x))
        print(k, max(a, key=lambda x: x[0])[:3], max(a, key=lambda x: x[0])[3][2 * k])
        for z in ("c", "d"):
            v = [u for u in a if u[1] == z]
            if v:
                print(len(v), max(v, key=lambda x: x[0])[:3])


def clean(s, fuel=50000, depth=0, lev=0):
    out = []
    d = defaultdict(list)
    k = 0
    while k < fuel:
        tag, n, z, s = excursion(s, fuel - k, q=int(s[0] == "0"), limit=depth)
        k += n
        x = z[0]
        if x not in ("A", "B", "D"):
            break
        out.append(x)
        for i in range(lev):
            d[i].append(z.get(i, ""))
    return "".join(out), k, tag, ["".join(d[i]) for i in range(lev)]
