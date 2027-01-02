"""One ternary evaluator for T19 and M7, checked against the word interpreters."""

from collections import Counter
import sys
from check_relay import NINE
from check_sister import jopen, predict
from tritwin import compute, jump, test
from negwords import graph
from negfib import advance

TEN = "11220112100201112020012121212212100221210"


def turn(t):
    if t is None:
        return None
    tag, x = t
    return ("N", x) if tag == "D" else ("D", "0" + x)


def word(w, plus, verbose=False):
    a = ("N", "")
    for k, s in enumerate(w):
        if verbose:
            print(k, a, "on", s)
        if s == "1":
            a = turn(a)
        elif a[0] == "D":
            a = ("D", jump(a[1], plus))
        else:
            y = compute(a[1], plus)
            if isinstance(y, list):
                assert plus
                return ("loop", y)
            if y == "limit":
                return ("limit", a)
            a = turn(y)
        if a is None:
            return "hit", k + 1
    return a


def check(w):
    a = word(w, False)
    b = word(w, True)
    assert (a[0] == "hit") == (jopen(w) is not None) == (advance(w) == 0)
    p = predict(w)[0]
    assert p == {"hit": "halt", "D": "sweep", "N": "sweep", "loop": "drift"}[b[0]], (w, b, p)
    return (a[0], b[0])


def inspect(w):
    from check_gold import encode
    from negwords import B, decode, N

    k = decode(w)
    prog = encode(B(k) + 1)
    assert advance(prog) == N(k)
    a, b = graph(w)
    assert a == "hit"
    assert word(prog, False) == ("N", w)
    assert word(prog + "0" * len(b), False) == ("hit", len(prog) + len(b))
    assert jopen(prog + "0" * (len(b) - 1)) is None
    ans = jopen(prog + "0" * len(b))
    assert ans is not None
    print(len(b), "additional blanks on", len(prog), "bits")
    print(prog)
    print("J answer", ans)
    for x in b:
        print(x)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        for x in sys.argv[1:]:
            for plus in (False, True):
                print("M7" if plus else "T19", word(x, plus, True))
    else:
        test()
        c = Counter(check(bin(n)[3:]) for n in range(1, 1 << 16))
        print(sum(c.values()), "complete programs", dict(c))
        assert word(NINE, False) == ("N", "1122011210020111202001212122")
        inspect(TEN)
