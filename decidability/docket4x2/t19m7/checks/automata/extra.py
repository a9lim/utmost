from calls import edges, valid
from random import choice, choices, randint, seed


def form(n):
    for i in range(n):
        w = (
            "1" * choice([1, 1, 1, 3, 3, 5, 7, 9, 11])
            + "0" * randint(1, 6)
            + "1"
            + "".join(choices(["01", "11", "00", "001", "0001", "1"], k=randint(0, 7)))
            + "".join(choices(["00", "11", "01"], k=randint(0, 10)))
            + "0011"
        )
        yield w


def extra():
    for m in range(1, 11):
        for n in range(1, 15):
            for x in ("11", "101", "00011", "0011", "1101", "001", "01", "1011"):
                for y in ("", "0", "1", "01", "001", "0001", "11"):
                    v = "1" * m + "0" * n + "1" + y + x
                    if m % 2:
                        yield from edges(v, (0, 1, 2))
    yield from (t for v in form(8000) for t in edges(v, (0, 1)))


if __name__ == "__main__":
    seed(23)
    for pair in extra():
        assert valid(*pair)
        print(*pair)
