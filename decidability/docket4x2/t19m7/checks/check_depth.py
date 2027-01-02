"""Audit the weighted-prefix census using direct trit words."""

from collections import Counter
from pathlib import Path
import sys
from check_down import cases, width, logs, h, orbit
from check_joint import TEN


def take(x, k):
    for i in range(len(x)):
        if width(x[:i]) >= k:
            return x[:i]
    return x


def depths(x):
    out = []
    for _ in range(1000):
        v = h(x)
        if not v or v[0] == "N" or v[1].startswith("2"):
            return out, not v
        m = next(j for j in range(len(x) + 1) if h(x[:j]) is not None)
        assert h(x[:m])[0] == "D" and v[1].startswith(h(x[:m])[1])
        out.append(width(x[:m]))
        x = v[1]
    raise AssertionError("step bound")


def guard(x, d, n):
    for _ in range(n):
        x = take(x, d + 1)
        p = h(x)
        if not p or p[0] != "D" or p[1].startswith("2"):
            return False
        if not any(width(x[:j]) <= d and h(x[:j]) for j in range(len(x) + 1)):
            return False
        x = p[1]
    return True


def check(limit=50, small=22):
    a, _ = logs(f"downall{limit}.log")
    b, _ = logs(f"downverify{limit}.log")
    c, _ = logs(f"depth{limit}.log")
    assert set(a) == set(b) == set(c) == set(range(limit + 1))
    for k in c:
        for name, val in c[k].items():
            assert a[k][name] == b[k][name] == val - int(k == 1 and name == "max_D")
    tab = Path(f"depth{limit}-min.log").read_text()
    assert tab == Path(f"depth{limit}-ver.log").read_text()
    rows = tab.splitlines()[1:]
    assert len(rows) == max(row["max_D"] for row in a.values())
    print("n  mixed depths, hit depths")
    for j, r in enumerate(rows, 1):
        m, count, hits, d, x, e, y = r.split()
        assert int(m) == j and int(count) >= int(hits)
        ds, ok = depths(x)
        assert width(x) <= limit and len(ds) >= j and max(ds[:j]) == int(d)
        assert len(depths(x[:-1])[0]) < j
        if y != "-":
            es, ac = depths(y)
            assert width(y) <= limit and ac and len(es) >= j and max(es[:j]) == int(e)
            assert len(depths(y[:-1])[0]) < j and int(e) >= int(d)
        else:
            assert hits == "0" and int(e) > limit
            es = []
        print(j, ds[:j], es[:j])

    checks = Counter()
    best = {}
    seen = {}
    for x in cases(small):
        ds, ok = depths(x)
        k, t = orbit(x)
        assert k == len(ds) and ok == (t == "hit")
        checks[t] += 1
        if x:
            ds0, ok0 = seen[x[:-1]]
            assert ds[: len(ds0)] == ds0 and (ok0 or len(ds) == len(ds0))
        seen[x] = ds, ok
        d = 0
        for j, q in enumerate(ds, 1):
            d = max(d, q)
            for ac in range(ok + 1):
                best[j, ac] = min(best.get((j, ac), 100), d)
            assert guard(x, d, j) and not guard(x, d - 1, j)
            u = take(x, d + 1)
            ud, uok = depths(u)
            assert width(u) <= d + 3 and len(ud) >= j and ud[:j] == ds[:j] and (not ok or uok)
    for j, r in enumerate(rows, 1):
        for ac, col in enumerate([3, 5]):
            d = int(r.split()[col])
            assert best.get((j, ac), 100) >= d
            if d + 3 <= small:
                assert best[j, ac] == d
    print("Words through width", small, sum(checks.values()), checks)
    print("Independent censuses through width", limit, "agree")
    ds, ok = depths(TEN)
    assert ok and len(ds) == 9
    print("Depths of the ten-call hit", ds)


if __name__ == "__main__":
    check(*map(int, sys.argv[1:]))
