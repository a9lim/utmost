from rowreader import *
from history import rawact
from functools import lru_cache

R = "110"


def minimal(a, w):
    z = rawact("T", a + w)
    if not z or not z.startswith(S):
        return
    l = -1
    r = len(w)
    while l + 1 < r:
        m = (l + r) // 2
        if rawact("T", a + w[:m]):
            r = m
        else:
            l = m
    d = w[:r]
    return d, z[len(S) : len(S) + r + len(a) - 16]


def circuits(a, depth):
    seen = {}
    titles = Counter()
    examples = {}

    def scan(w):
        l = []
        for i in range(50):
            b = minimal(a, w)
            if not b:
                return
            x, y = b
            if x in seen:
                if x in l:
                    t = l[l.index(x) :]
                    yield t
                return
            seen[x] = y
            l.append(x)
            titles[len(l)] += 1
            examples[len(l)] = l[:]
            w = y

    def generate(w, k):
        if rawact("T", a + w):
            yield from scan(w)
            return
        if k:
            for i in "01":
                yield from generate(w + i, k - 1)

    yield from generate("", depth)
    print("examined", len(seen), titles, examples.get(max(titles, default=0)), flush=True)


if __name__ == "__main__":
    for i in range(3):
        for j in range(3):
            for c in circuits(g(i, j), int(sys.argv[1])):
                print(i, j, c)
