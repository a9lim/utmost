"""Look for persistent information in the two underflow markers."""

from lookup import *
from indexread import graphF
from collections import Counter, deque
from functools import lru_cache

Z0 = rawact("T", failed[len(S) :])
Z1 = rawact("T", blocked[len(S) :])


@lru_cache(120000)
def nxt(x, k):
    if not x:
        return
    t = rawact(p(*k), x)
    return t and t[:106]


def type_of(w):
    if not w:
        return "-"
    for b, x in [
        ("0", failed),
        ("1", blocked),
        ("F", signal),
        ("K", sink),
        ("H", Z0[:21]),
        ("S", S),
    ]:
        if w.startswith(x):
            return b
    return "E" if w.find("0") % 2 == 0 else "O"


def explore(n=5, cap=30000):
    graph = graphF(n)
    ws = deque([(signal, Z0, Z1, [])])
    short = lambda w: w and w[:24]
    found = {}
    seen = set()
    while ws and len(seen) < cap:
        x, a, b, t = ws.popleft()
        key = x, short(a), short(b)
        if key in seen:
            continue
        seen.add(key)
        for k, r in graph[x].items():
            aa = nxt(a, k)
            bb = nxt(b, k)
            if not aa or not bb:
                continue
            u = t + [k]
            if r == signal:
                s = type_of(aa) + type_of(bb)
                if s not in found:
                    found[s] = u
                    if set(s) <= set("01FKH"):
                        print(s, u, flush=True)
            if aa.startswith(S) and bb.startswith(S):
                continue
            if (r, short(aa), short(bb)) not in seen:
                ws.append((r, aa, bb, u))
    print(len(seen), len(ws), len(found), flush=True)
    return found


if __name__ == "__main__":
    explore(6)
