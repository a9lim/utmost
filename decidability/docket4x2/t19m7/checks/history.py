"""Explore which stacks a new program builds from saved state transitions."""

from automaps import C, D, Q, R, rawact, act, getmap
from check_control import expand


def residual(p, x, limit=50000):
    """Stop when the rightmost J would inspect the unknown suffix."""
    w = p[::-1].translate(str.maketrans("T0", "J1")) + x
    for _ in range(limit):
        i = w.rfind("J")
        if i < 0:
            return w
        a = w[i + 1 :]
        k = a.find("0")
        if k < 0:
            return w
        if k % 2 == 0:
            w = w[:i] + "0" * (k + 2) + "1" + a[k + 1 :]
            continue
        j = a.find("1", k)
        if j < 0:
            return w
        w = w[:i] + "1" + "J" * ((k + 1) // 2) + "1" * (j - k - 1) + "J" + a[j + 1 :]
    raise RuntimeError()


def show():
    for i, w in enumerate(R):
        p = [
            "000T0T0TT",
            "TTTTT0T0T",
            "TTTTTT0T0T",
            "0TTTTT0T0T",
            "TTTTT0T0T",
            "TT0TT0T0T",
            "TTTT0T0TT",
        ][i]
        print(i, w, p)
        for t in (C * 7, D):
            y = rawact(t, w)
            if not y.startswith(w):
                continue
            u = y[len(w) :]
            print("saved", u)
            for n in range(4):
                print(n, residual(p, w + u * n))


if __name__ == "__main__":
    show()


def inst(p):
    return p[::-1].translate(str.maketrans("J1", "T0"))


def loops(w, n=28, cap=100000):
    seen = {w}
    z = [(w, "")]
    for _ in range(n):
        nxt = []
        for x, t in z:
            for c in "T0":
                y = rawact(c, x)
                if y is None or y in seen:
                    continue
                seen.add(y)
                p = t + c
                if y.startswith(w):
                    yield p, y[len(w) :]
                    continue
                nxt.append((y, p))
        z = nxt
        if not z or len(seen) >= cap:
            return


def translate(g, n):
    t = "J" + "1" * n
    x = residual(inst(t), g)
    if x.endswith(t) and "0" not in x:
        return inst(x[: -len(t)])


def decoded(i=3, n=3, k=25):
    for p, g in loops(R[i], k):
        d = translate(g, n)
        if d:
            yield p, g, d


def transform(d):
    return tuple(
        next((j for j, x in enumerate(R) if y and y.startswith(x)), None)
        for y in [rawact(d, x) for x in R]
    )


def triggers(w, n=17, cap=50000):
    seen = {w}
    z = [(w, "")]
    for _ in range(n):
        nxt = []
        for x, t in z:
            p = t + "T"
            y = rawact("T", x)
            if y is None:
                r = residual("T", x)
                v = r.rsplit("J", 1)[1]
                if "0" not in r and "0" not in v:
                    yield p, len(v), inst(r[: len(r) - 1 - len(v)])
            for c, b in [("T", y), ("0", "1" + x)]:
                if b is None or b in seen:
                    continue
                seen.add(b)
                nxt.append((b, t + c))
        z = nxt
        if not z or len(seen) >= cap:
            return


def outcome(x):
    return None if not x else (len(x) - len(x.lstrip("1"))) % 2


def findreads():
    import collections

    for i in [3, 0, 6]:
        ts = {}
        for p, n, u in triggers(R[i]):
            ts.setdefault(n, []).append((p, u))
        print("triggers", i, {k: (len(t), t[0]) for k, t in ts.items()}, flush=True)
        for n, t in ts.items():
            ds = sorted(decoded(i, n), key=lambda q: len(q[1]))
            print("letters", len(ds), flush=True)
            states = {}
            for j in range(7):
                x = rawact("T", "1" * n + R[j])
                if x:
                    states[R[j]] = x
            hit = set()
            for a, g, d in ds:
                for r, z in states.items():
                    data = []
                    x = z
                    for k in range(25):
                        x = rawact(d, x[:70])
                        if not x:
                            break
                        data.append(x)
                    if len(data) < 25:
                        continue
                    if data[-1][:35] == data[-2][:35]:
                        continue
                    sig = tuple(v[:45] for v in data[-7:])
                    if sig in hit:
                        continue
                    hit.add(sig)
                    for p, u in t[:60]:
                        q = [outcome(rawact(u, y)) for y in data]
                        if None in q or len(set(q[-6:])) < 2:
                            continue
                        print("HIT", i, n, a, g, d, p, u, r, "".join(map(str, q)), flush=True)
                        break
            print("distinct", i, n, len(hit), flush=True)
