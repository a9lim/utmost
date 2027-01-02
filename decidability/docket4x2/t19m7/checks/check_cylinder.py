"""Finite ranges of the negative trit orbit, computed without trirules."""

from collections import Counter
import sys
from tricylinder import Index, compose, load
from negwords import q, h
from triring import tw


def verify(file, depth=18, slow=False):
    db = Index(load(file))
    # A finite prefix has determined the tag exactly when h returns.
    # Check that every continuing minimal domain occurs once.
    total = Counter()

    def visit(s, d):
        v = h(s)
        if not v:
            if d:
                for i in "012":
                    visit(s + i, d - 1)
            return
        if v[0] != "D" or v[1].startswith("2"):
            return
        t = v[1]
        k = tw(s) + 1 - tw(t)
        assert k > 0 and t
        assert db.rules[s] == (s, t, k)
        total[len(s)] += 1

    if slow:
        visit("", depth)
    else:
        for u, v, k in db.rules.values():
            assert h(u) == ("D", v) and not h(u[:-1]) and k > 0 and v[0] != "2"
            total[len(u)] += 1
    assert sum(total.values()) == len(db.ss)
    print("domains", sum(total.values()), "depth", depth, flush=True)
    curr = list(db.rules.values())
    for i in range(1, 40):
        assert curr and len(set(u for u, _, _ in curr)) == len(curr)
        assert all(tw(v) + k == tw(u) + i for u, v, k in curr)
        example = min(curr, key=lambda e: (tw(e[0]), e[0]))
        print("consecutive", i, "count", len(curr), "sample", example, flush=True)
        if not curr:
            break
        curr = [r for a in curr for r in db.extend(a)]
        if not curr:
            print("empty at length", i + 1, flush=True)
            return i
    raise RuntimeError("depth limit")


if __name__ == "__main__":
    assert verify(sys.argv[1], slow="--slow" in sys.argv) == 6
