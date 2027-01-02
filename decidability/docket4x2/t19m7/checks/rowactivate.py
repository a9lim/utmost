from rowrepeat import *
from history import residual, inst, rawact
from collections import defaultdict, deque
from flex import p, parse
from itertools import product

r1 = "100101110000001000100010"
d1 = "100101"


def rows(n, ok=True):
    return [
        (g(i, j), p(i, j), (i, j)) for d in range(n + 1) for i in range(d + 1) if (j := d - i) >= 0
    ]


def schedule(start=r1, width=3, limit=9, cap=30000):
    gs = rows(width)
    que = deque([(start, [])])
    seen = set()
    examples = {}
    while que:
        s, path = que.popleft()
        if s in seen:
            continue
        seen.add(s)
        if len(seen) > cap:
            return
        u = rawact("T", s)
        if not u:
            print("EXEC", s, path, residual("T", s), flush=True)
            return
        if len(path) >= limit:
            continue

        def compress(y):
            if y.startswith(S):
                return y[len(S) :]

        for a, b, c in gs:
            v = rawact(b, u)
            if not v:
                print("READ", s, path + [c], residual(b, u), flush=True)
                return
            if (t := compress(v)) is not None:
                if t.startswith(start):
                    continue
                que.append((t, path + [c]))
                if len(path) not in examples:
                    print("record", t, path + [c], flush=True)
                    examples[len(path)] = 1
            else:
                for j in range(3):
                    v = rawact(gs[0][1], v)
                    if not v:
                        print("LATE", s, path + [c], j + 1, flush=True)
                        return
                    if (t := compress(v)) is not None:
                        if not t.startswith(start):
                            que.append((t, path + [c] + [(0, 0)] * (j + 1)))
                        break
    print(len(seen))


if __name__ == "__main__":
    schedule(r1, *map(int, sys.argv[1:]))


def walk(width, depth, limit=250000, start=r1):
    gs = rows(width)
    que = deque([(start, [])])
    seen = set()
    counters = Counter()
    while que:
        s, path = que.popleft()
        if s in seen:
            continue
        seen.add(s)
        if len(seen) > limit:
            break
        u = rawact("T", s)
        if not u or len(path) >= depth:
            continue
        counters[len(path)] += 1
        for a, b, c in gs:
            v = rawact(b, u)
            if not v or not v.startswith(S):
                continue
            t = v[len(S) :]
            if t.startswith(start):
                yield path + [c], t[len(start) :]
            else:
                que.append((t, path + [c]))
    print("visited", len(seen), counters)


a, b, c = g(0, 0), g(1, 0), g(0, 1)
h = g(0, 2)
j = g(0, 3)
z = "00001010000101010010100101100101"
f = "1101101101100101"
y = "1100100010111010100010100101100101"
r2 = rawact("T", a + r1)[len(S) :]
r3 = rawact("T", b + r2)[len(S) :]
q0 = inst(residual("T", a + r3))
L = q0[4:]


def qc(d, tag="0T0T"):
    t = residual(tag, d)
    u = inst(t)
    if u.startswith(tag) and "0" not in t:
        return u[len(tag) :]


acts = [qc(t) for t in (d1 * 2, f, z, y)]
