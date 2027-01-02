from indexread import *


def paths(n=6, cap=100000):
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
                    yield z, rs, t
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


def classify(n=6):
    seen = set()
    cases = Counter()
    for z, rs, x in paths(n):
        while x.startswith(S + GAMMA):
            x = S + x[len(S + GAMMA) :]
        i, b = dead(x)
        if b.startswith(failed):
            b = failed
        if b.startswith(blocked):
            b = blocked
        r = "".join(p(*k) for k in rs)
        y = rawact("T" + r, b[len(S) :])
        key = i, b[:72], str(y)[:72]
        cases[i, b == failed, b == blocked] += 1
        if y and y.startswith(b):
            print("FOUND", z, rs, i, b, y, flush=True)
            return
        if key not in seen and len(seen) < 15:
            seen.add(key)
            print("cand", rs, "hit", i, "b", len(b), b[:75], str(y)[:75], flush=True)
    print(cases)


if __name__ == "__main__":
    classify()
