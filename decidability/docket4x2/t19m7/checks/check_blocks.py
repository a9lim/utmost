"""Cross-check T19 macro rules and the translation of the narrowed tests."""

from itertools import product
from blocks import A, B, L, T, tau, parse
from difference import d, und
from pattern_obstruction import H


def even_words(limit):
    for n in range(limit + 1):
        for bits in product("01", repeat=n):
            w = "".join(bits)
            if w.count("1") % 2 == 0:
                yield w


def repeat(n, x):
    for _ in range(n):
        if x is None:
            return
        x = T(x)
    return x


def zeros(n, x):
    return None if x is None else "0" * n + x


def tight(x):
    k, b, r = parse(x)
    rest = x[k + 2 + sum(2 * j + 2 for j in b[:2]) :]
    if len(b) >= 2 and b[0] == 1 and rest.startswith("1"):
        return
    if len(b) >= 3:
        t = x[k + 2 + sum(2 * j + 2 for j in b[:3]) :]
        assert t.index("1") % 2 == 0, x
    else:
        raise AssertionError((x, k, b, r))


def verify_macros(limit=8):
    count = 0
    for v in even_words(limit):
        for i, j, s in product(range(3), repeat=3):
            h = "0" * (2 * s + 1) + "10" + B(j) + B(i)
            f = repeat(1, zeros(1, T("01" + v)))
            assert T(h + v) == L(s, L(j, zeros(2 * i, f)))
            for l in range(2):
                t = h + B(l) + v
                u = "0" * (2 * i) + "10" + B(1) + B(l) + "1" + tau(v)
                assert T(t) == L(s, L(j, u))
                core = A(s, 1) + "01" + B(i) + v
                assert T(core) == "010" + B(0) * s + B(1) + B(i) + "1" + tau(v)
                assert T(A(j, 2 * l + 1) + core) == "010" + B(0) * j + B(l + 1) + T(core)[3:]
                top = parse(T(core))[1][0]
                rest = T(core)[3 + len(B(top)) :]
                assert T(A(j, 2 * l) + core) == L(j, L(l, L(1 + top, zeros(1, T(tau(rest))))))
                count += 1
    print("checked", count, "block parameter tuples")


def verify_boundary(limit=9):
    count = 0
    for v in even_words(limit):
        tail = und(v)
        assert not tail or tail[0] == "0"
        for a, s, i in product(range(3), repeat=3):
            raw = "1" * (2 * s + 3) + "00001" + "0" * (2 * i + 1) + "101" + "1" * (2 * a + 1) + tail
            diff = "0" * (2 * s + 1) + "10" + B(1) + B(i) + "1" + "0" * (2 * a + 1) + "1" + v
            assert d(raw[1:]) == diff
            assert T(diff) == L(
                s, L(1, zeros(2 * i, repeat(1, zeros(2, repeat(2, "0" * (2 * a + 1) + "1" + v)))))
            )
            H.cache_clear()
            for extra in [False, True]:
                w, x = raw, diff
                for n in range(6):
                    tight(x)
                    w = H(w)
                    x = T(x)
                    assert (None if w is None else d(w[1:])) == x
                    if x is None:
                        break
                    if extra and n == 0:
                        w = "1" + w
                        x = "0" + x
            count += 1
    print("checked", count, "narrow tests with both continuations through six crossings")


if __name__ == "__main__":
    verify_macros()
    verify_boundary()
