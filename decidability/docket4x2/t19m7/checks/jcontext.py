from jrank import *
from itertools import product


def contexts(k, d, mode):
    if mode == "bits":
        return ["".join(a) for a in product("1J", repeat=k - 1)]
    return ["J".join("1" * x for x in a) for a in product(range(d + 2), repeat=k)]


def sc(w, k, d, mode):
    if mode == "bits":
        x = tuple(w)
        cost = 0
    else:
        # omit the very first gap before the initial J
        x = tuple(len(a) for a in w.split("J")[1:])
        x = tuple(i if i < d else d + (i - d) % 2 for i in x)
    y = Counter(x[i : i + k] for i in range(len(x) - k + 1))
    y["l",] = w.count("1")
    y["j",] = w.count("J")
    return y


def probe(p, k, d=1, mode="runs", verbose=False):
    c = contexts(k, d, mode)
    print("probe", mode, k, d, len(p), len(c), flush=True)
    z = fit(((q + a, q + b) for a, b in p for q in c), lambda u: sc(u, k, d, mode))
    if z and verbose:
        print("fit", len(z), [(k, round(v, 5)) for k, v in z.items()], flush=True)
    return z


if __name__ == "__main__":
    import sys

    n, N, ex = map(int, sys.argv[1:])
    p = allpairs(n, N, ex)
    print(len(p), max(map(lambda t: len(t[0]), p)), flush=True)
    for d in [1, 2, 3]:
        for k in [1, 2, 3]:
            z = probe(p, k, d, verbose=True)
            if z:
                break
