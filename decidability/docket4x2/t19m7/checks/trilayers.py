from tridouble import *
from collections import defaultdict


def blockword(z):
    return "".join(B if d == "0" else c for d in z)


def divide(v):
    w = ""
    while v:
        if v.startswith(B):
            w += "0"
            v = v[len(B) :]
        elif v.startswith(c):
            w += "1"
            v = v[len(c) :]
        else:
            break
    return w, v


def chain(n, pre="00"):
    yield "", *feed(S, 1, B * len(pre) + c)
    s, k = feed(S, 1, B * len(pre) + c)[1:]
    q = [("", s, k)]
    while q:
        w, x, b0 = q.pop()
        if len(w) >= n:
            continue
        for d, block in [("0", B), ("1", c)]:
            t, v, k = feed(x, b0, block)
            if t == "H":
                q.append((w + d, v, k))
                yield w + d, t, v, k


def meta(n):
    out = Counter()
    e = {}
    for w, t, v, k in chain(n):
        if k != 1 or not v.endswith(S):
            continue
        q = v[: -len(S)]
        while q.endswith(U):
            q = q[: -len(U)]
        if q.endswith("t"):
            pass
        if w.endswith("0"):
            continue
        z = word(q)
        p = effect(z, ("N", P))
        label = p[0]
        if label == "N" and not p[2] and p[1].startswith(P):
            r, y = divide(p[1][len(P) :])
            label = "write" if y else "go"
        out[label] += 1
        if out[label] < 3:
            print("map", label, "001" + w, z[:50], p[:3] if label != "H" else "-", flush=True)
        e.setdefault(label, (w, z))
    print("edge", out)


if __name__ == "__main__":
    meta(int(sys.argv[1]))
