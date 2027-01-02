"""Look for a second persistent state when scanning transparent records."""

from row import S, U, P, G
from flex import p, g
from history import rawact, inst, residual, triggers
from automaps import R
from random import choices, seed
from collections import Counter, defaultdict, deque


def records(n=5):
    return [(i, j) for j in range(n) for i in range(n)]


def destinations(x, n=5, w=40):
    for b in records(n):
        y = rawact(p(*b), x)
        if y and y.find("0") % 2 and not y.startswith(S):
            yield b, y[:w]


def make(n=5, width=40, cap=3000):
    seed(15)
    roots = R + ["".join(choices("01", k=65)) for _ in range(4000)]
    roots = [x for w in roots if (x := rawact("T" + P[2], w)) and x.find("0") % 2]
    graph = {}
    todo = deque(set(x[:width] for x in roots))
    while todo and len(graph) < cap:
        x = todo.popleft()
        if x in graph:
            continue
        d = dict(destinations(x, n, width))
        graph[x] = d
        for t in d.values():
            if t not in graph:
                todo.append(t)
    print("graph", len(graph), len(todo), "branches", sum(map(len, graph.values())), flush=True)
    return graph


def returnpath(graph, x, t):
    todo = deque([(x, [])])
    done = set()
    while todo:
        y, d = todo.popleft()
        if y in done:
            continue
        if y == t:
            return d
        done.add(y)
        for k, r in graph.get(y, {}).items():
            if r not in done:
                todo.append((r, d + [k]))


def find(graph):
    paths = {}
    non = 0
    for x, next in graph.items():
        a = next.get((0, 0))
        if not a:
            continue
        non += 1
        for b, y in graph.get(a, {}).items():
            if min(b) > 0 or b[1] > 1:
                continue
            u = returnpath(graph, y, x)
            if u != None:
                if b not in paths or len(u) < len(paths[b][0]):
                    paths[b] = (u, x)
    print("P2 steps", non, "found", len(paths))
    for k, v in paths.items():
        print(k, *v)


if __name__ == "__main__":
    for n in [4, 6, 9, 13]:
        find(make(n))

signal = "1111100001010100101000100"
end = "10110111001000101000100"
release = [(0, 0), (2, 0), (1, 4)]


def script(rec):
    a = "TT00T0TT000TT"
    v = inst(residual(a, S))
    q = "".join(p(*b) for b in rec)
    assert q.startswith(v[1:])
    r = a + q[len(v) - 1 :]
    assert inst(residual(r, S)) == "T" + q
    return r, q


D, Q = script(release)
GAMMA = "".join(g(*t) for t in release[::-1])
from check_counter import INC, CELL

sink = "111111100001000001010"
up = INC + Q[len(P[2]) :]
cell = GAMMA[: -len(G[2])] + CELL
test = "T00T0"
zero = Q[-29:] + Q
blocked = rawact(D + Q, signal)[:71]
failed = rawact(zero, S)[:90]
finish = "TTT00T0TT0T0T0"
assert rawact(finish, S).startswith(R[0]) and rawact(finish, signal).startswith(R[4])
assert rawact(D, blocked).startswith(blocked)
assert rawact(D, failed).startswith(failed)
assert rawact(zero, signal).startswith(signal)
