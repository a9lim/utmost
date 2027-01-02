from triread import *
from trireg import U, V
from tripositive import late

W = "1001000000100010001001"
G = "0100121200012102"
R = "111000000011110111100001100011001101"
Q = "100100101"


def run(x, g):
    r, y, k = feed(S, 1, x)
    if r == "H":
        return ("X", y, k)
    return eat(y, g, r, k)


def test(M):
    c = Counter()
    e = {}
    for x in words(M, lo=1):
        a, b = [run(x, g) for g in (U * 4, U + V + U)]
        if a == b:
            continue

        def kind(a):
            r, y, k = a
            if r == "H":
                return "hit" if late(r, y, k) else "H"
            if r == "N" and y.startswith(P):
                return "OK"
            return r

        q = kind(a), kind(b)
        c[q] += 1
        e.setdefault(q, (x, a, b))
    print(c)
    for k in e:
        print(k, *e[k])


if __name__ == "__main__":
    test(int(sys.argv[1]))
