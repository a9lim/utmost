"""Look for instruction variants transmitting a value at selected index."""

from carry import *
from zeroprobe import dead
from functools import lru_cache


@lru_cache(None)
def alternatives(k):
    z = p(*k)
    a = [z]
    if k[1] == 0:
        a += ["TTT0TT00T0T00"[:-1] + "T" * k[0] + "0", "TT0000T00000T000"[:-1] + "T" * k[0] + "0"]
    else:
        a += ["TTT0TT00" + z[9:]]
    for t in a:
        assert rawact(t, S) == S + g(*k), (k, t, z)
    return a


@lru_cache(120000)
def apply(t, x):
    if not x:
        return
    return rawact(t, x)


def pref(x):
    return x and x[:42]


def graphF(n=5, width=42, cap=18000):
    todo = deque([signal])
    seen = {}
    while todo and len(seen) < cap:
        x = todo.popleft()
        if x in seen:
            continue
        d = {}
        for b, y in destinations(x, n, width):
            if y.startswith(signal):
                y = signal
            d[b] = y
            if y not in seen:
                todo.append(y)
        seen[x] = d
    ok = {signal}
    while True:
        t = {x for x, v in seen.items() if ok.intersection(v.values())}
        if t.issubset(ok):
            break
        ok |= t
    print(
        "graph",
        len(seen),
        len(ok),
        "arcs",
        sum(x in ok and y in ok for x, v in seen.items() for y in v.values()),
        flush=True,
    )
    return {x: {b: y for b, y in seen.get(x, {}).items() if y in ok} for x in ok}


def branch(n=5, cap=80000):
    graph = graphF(n)
    todo = deque([(signal, signal, sink, [], [])])
    seen = set()
    examples = Counter()
    while todo and len(seen) < cap:
        x, a, b, ws, rs = todo.popleft()
        if (x, a, b) in seen:
            continue
        seen.add((x, a, b))
        if x == signal and ws:
            qa = apply(D, a)
            qb = apply(D, b)
            examples[str(qa)[:12], str(qb)[:12]] += 1
            if qb and qb.startswith(sink):
                z = "".join(ws)
                t = rawact(z + D, signal)
                if dead(t):
                    print("HIT", z, z + D, rs, t, dead(t), flush=True)
                    return z
        if not b or b.startswith(S):
            continue
        for k, r in graph[x].items():
            for t in alternatives(k):
                u = apply(t, b)
                if not u or u.startswith(S):
                    continue
                v = apply(t, a)
                if not v or pref(u) == pref(v):
                    continue
                todo.append((r, pref(v), pref(u), ws + [t], rs + [k]))
    print(len(seen), len(todo), examples.most_common(10), flush=True)


if __name__ == "__main__":
    for n in [4, 6, 9, 12]:
        if branch(n):
            break

seq = [(1, 0), (1, 5), (2, 0), (1, 4)]
writer = "".join(alternatives(k)[j] for k, j in zip(seq, [0, 0, 1, 0]))
rev = "".join(p(*k) for k in seq)
tapelet = "".join(g(*k) for k in seq[::-1])
assert rawact(writer, S) == rawact(rev, S) == S + tapelet
assert inst(residual("T", tapelet)) == "T" + rev
assert rawact(rev, signal).startswith(signal)
assert rawact(writer + D, sink).startswith(sink)
