from carry import *
import time


def dead(a, steps=4, w=70):
    if not a:
        return
    while a.startswith(S + GAMMA):
        a = S + a[len(S + GAMMA) :]
    if not a.startswith(S):
        return
    for i in range(steps):
        if not a or not a.startswith(S):
            return
        y = rawact(D, a)
        if not y:
            return
        if y.startswith(a):
            return i, a
        for j in range(len(S), min(len(a), len(y)) + 1):
            if a[j - 1] != y[j - 1]:
                break
            if rawact(D, a[:j]):
                return i, a[:j]
        a = y
        while a.startswith(S + GAMMA):
            a = S + a[len(S + GAMMA) :]
    return


def find(depth=19, width=32, cap=300000):
    z = [(signal, S, "")]
    suffixes = ["", Q, Q[len(P[2]) :], p(1, 4)]
    for v in [Q, D]:
        for i in range(1, len(v) + 1):
            if v[-i:] not in suffixes:
                suffixes.append(v[-i:])
    suffixes = [v for v in suffixes if len(v) == 0 or v[-1] == "0"]
    carry = {}

    def ff(a):
        if a not in carry:
            carry[a] = [v for v in suffixes if (x := rawact(v, a)) and x.startswith(signal)]
        return carry[a]

    seen = set()
    h = Counter()
    for i in range(depth + 1):
        next = []
        for a, b, q in z:
            if (a, b) in seen:
                continue
            seen.add((a, b))
            for v in ff(a):
                t = rawact(v, b)
                if not t:
                    continue
                h[t[:12]] += 1
                for cut in ["", Q]:
                    u = rawact(cut, t)
                    if dead(u):
                        print("HIT", q + v + cut, len(q + v + cut), u, dead(u), flush=True)
                        print("results", rawact(q + v + cut, signal), rawact(q + v + cut, S))
                        return q + v + cut
            for c in "0T":
                x = rawact(c, a)
                if not x:
                    continue
                y = rawact(c, b)
                if not y:
                    continue
                if x.startswith(y) or y.startswith(x):
                    continue
                next.append((x[:width], y[:width], q + c))
        print(i, len(seen), len(next), len(carry), h.most_common(5), flush=True)
        if len(seen) > cap:
            break
        z = next


if __name__ == "__main__":
    find()
