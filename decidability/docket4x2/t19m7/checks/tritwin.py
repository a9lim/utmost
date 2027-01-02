"""The same ternary call with two different endpoint conventions."""

from negwords import A, B, Q, S, N, D, R, decode, encode
from fibscalar import scalar
from functools import lru_cache


def dual(w):
    return w.translate(str.maketrans("01", "10"))


def val(w):
    return decode(dual(w))


def reprW(n):
    return dual(encode(n))


def jump(w, positive=True):
    n = len(w) - len(w.lstrip("0"))
    return "1" * n + (
        ("2" if w[n] == "1" else "10") + w[n + 1 :] if n < len(w) else ("1" if positive else "")
    )


class Repeat(Exception):
    pass


class Limit(Exception):
    pass


class Halt(Exception):
    pass


def compute(w, plus=True, cap=30000):
    budget = cap
    active = []
    seen = set()

    def q(w):
        return jump(w, plus)

    @lru_cache(None)
    def h(w):
        nonlocal budget
        budget -= 1
        if w in seen:
            raise Repeat(active[active.index(w) :])
        if budget < 0 or len(active) >= 300:
            raise Limit
        active.append(w)
        seen.add(w)
        v = step(w)
        active.pop()
        seen.remove(w)
        return v

    def step(w):
        if not w:
            raise Halt
        i, u = w[0], w[1:]
        if i == "2":
            return "D", "2" + q(u)
        t, x = h(u)
        if i == "1":
            if t == "N":
                return "D", "1" + q(x)
            r, y = h(x)
            return ("N", y) if r == "D" else ("D", "0" + y)
        if t == "D":
            return "D", q(q(x))
        return h("1" + x)

    try:
        return h(w)
    except Halt:
        return None
    except Repeat as e:
        return e.args[0]
    except Limit:
        return "limit"
    finally:
        h.cache_clear()


def test(m=12000):
    from negwords import h
    from collections import Counter

    cnt = Counter()
    for n in range(m):
        w = reprW(n)
        assert compute(w, False) == h(w)
        x = compute(w)
        assert val(jump(w)) == A(n)
        a = scalar(N(n))
        if x is None:
            assert a is None, (w, n, a)
        elif isinstance(x, list):
            assert [N(val(t)) for t in x] == a, (w, n, a, x)
        else:
            c, t = x
            assert a == (B if c == "D" else N)(val(t)), (w, x, a, N(n))
        cnt["halt" if x is None else "repeat" if isinstance(x, list) else x[0]] += 1
        if N(n) == 2140:
            print(w, x)
    print(cnt)


if __name__ == "__main__":
    test()
