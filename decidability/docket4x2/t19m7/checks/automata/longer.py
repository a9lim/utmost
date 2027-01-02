from calls import edges, valid
import sys
from random import choices, randint, seed


def long_edges():
    for m in (8, 13, 16, 24, 43, 60, 92):
        for a in range(1, 6):
            for b in range(1, 8):
                for mid in [f"{'0' * m}1", f"{'1' * m}01", "01" * m, "10" * m]:
                    for w in [
                        "1" + "0" * a + "1" * b + mid + "001",
                        "1" * (2 * a + 1) + "0" * b + "1" + mid + "011",
                        "1" * (2 * a + 1) + "0" * b + "1" + mid + "101101",
                    ]:
                        yield from edges(w, (0, 1, 3))
    seed(23)
    for i in range(10000):
        w = (
            "1" * randint(1, 6)
            + "0" * (2 * randint(1, 5))
            + "1"
            + "".join(
                choices(["01", "11", "001", "0001", "0111", "1", "000", "0011"], k=randint(4, 19))
            )
            + "1"
        )
        yield from edges(w, (0, 1, 2))


if __name__ == "__main__":
    s = set()
    for x in long_edges():
        if x not in s and max(map(len, x)) < 220:
            assert valid(*x)
            print(*x)
            s.add(x)
