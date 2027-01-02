from collections import Counter
from jstack import *
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from random import choices, randint, choice, seed


def encode(w):
    return " ".join(map(str, map(len, w.split("J"))))


def good(w):
    i = w.rfind("J")
    if i < 0:
        return False
    k = w.rfind("J", 0, i)
    return k >= 0 and (i - 1 - k) % 2 == 0


def random_events(N):
    for _ in range(N):
        d = randint(4, 17)
        m = [choice([0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 7, 9, 10]) for j in range(d)]
        m[-1] = 2 * choice([0, 0, 0, 0, 0, 1, 1, 1, 2, 3, 5])
        m[-2] = 2 * choice([0, 0, 0, 0, 1, 1, 1, 2, 3, 5])
        yield "".join("J" + "1" * k for k in m)


def rel(words, extra=0):
    # Discard any rule that already stops regardless of the initial stack.
    seen = set()
    for w in words:
        if not good(w):
            continue
        while x := nxt(w):
            p, a, b, _ = x
            if (a, b) in seen:
                break
            seen.add((a, b))
            if not good(b):
                break
            w = p + b
            if extra and short(b, extra):
                continue
            yield a, b


def short(w, k):
    for j in range(k):
        q = nxt(w)
        if q:
            w = q[0] + q[2]
        else:
            for s, e in trajectory(w):
                pass
            return e == "stop"
        if not good(w):
            return True
    return False


def allpairs(n, N, extra=0):
    seed(42)
    import itertools

    return sorted(
        rel(itertools.chain(*[events(i) for i in range(7, n + 1)], random_events(N)), extra),
        key=lambda p: (len(p[0]), p),
    )


def feat(w, k, mode, d):
    if mode == "bits":
        x = tuple(w)
    elif mode == "tile":
        x = tuple(w.replace("J", "ab"))
    else:
        x = tuple(len(a) for a in w.split("J"))
        if d:
            x = tuple(i if i < d else d + (i - d) % 2 for i in x)
    y = Counter()
    # count suffix-oriented windows. The word is Q ++ w. We assume a common
    # left context for this pass. A proof must handle all possible contexts.
    for i in range(len(x)):
        y["p", x[i : i + k]] += 1
    y["l",] = w.count("1")
    y["j",] = w.count("J")
    return y


def fit(p, fn, verbose=False):
    col = {}
    rows = {}
    ii = []
    jj = []
    dd = []
    for a, b in p:
        q = fn(a)
        q.subtract(fn(b))
        t = frozenset((k, v) for k, v in q.items() if v)
        if t in rows:
            continue
        i = len(rows)
        rows[t] = (a, b)
        for k, v in t:
            if k not in col:
                col[k] = len(col)
            ii.append(i)
            jj.append(col[k])
            dd.append(v)
    m = coo_matrix((dd, (ii, jj)), shape=(len(rows), len(col)))
    r = linprog(
        np.zeros(len(col)),
        A_ub=-m,
        b_ub=-np.ones(len(rows)),
        bounds=(0, None),
        options={"time_limit": 4, "threads": 1},
    )
    print(m.shape, r.status, flush=True)
    if r.success:
        return {k: r.x[i] for k, i in col.items() if abs(r.x[i]) > 1e-8}


if __name__ == "__main__":
    import sys

    n, N, ex = map(int, sys.argv[1:])
    p = allpairs(n, N, ex)
    print(len(p), max(map(lambda t: len(t[0]), p)), flush=True)
    for mode in ("bits", "runs"):
        for d in [0] if mode == "bits" else [1, 2, 3, 4]:
            for k in range(1, 10 if mode == "bits" else 6):
                print(mode, d, k, end=" ", flush=True)
                z = fit(p, lambda w: feat(w, k, mode, d))
                if z:
                    print("fit", len(z), list(z.items())[:3])
                    break
