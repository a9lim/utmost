"""Side automata for the closed set of `1LB0RB---_2LA1LB1RA`, written out.

Its right cycler is `L 10100101 A:[0]` with blanks to the right and any `L`;
38 steps later the same eight cells stand two places further right. Over the
cycle the head never goes left of the first of the eight cells, so each of
the 38 shapes is: the cells from there to the head (a suffix of the left
half-tape), and the whole right half-tape, exactly, before blanks.

Left: which of those suffixes the half-tape ends with (the longest one), and
whether it is blank, which is the left escape. Right: the right half-tapes
of the cycle, exactly; everything else is one state.

Prints the two tables in the form `examples/docket.rs` reads. With `orbit`
as an argument, prints the 38 shapes instead.
"""
import sys

SPEC = "1LB0RB---_2LA1LB1RA"
TABLE = {(0, 0): (1, -1, 1), (0, 1): (0, 1, 1), (1, 0): (2, -1, 0), (1, 1): (1, -1, 1), (1, 2): (1, 1, 0)}
PATTERN = [1, 0, 1, 0, 0, 1, 0, 1]


def orbit():
    """(suffix of the left half-tape, state, head symbol, right half-tape) for
    each step of one period, the suffix counted from the first cell the
    period still visits."""
    cells = dict(enumerate(PATTERN))
    pos, q = len(PATTERN), 0
    steps = []
    for _ in range(38):
        steps.append((pos, q, dict(cells)))
        w, d, p = TABLE[(q, cells.get(pos, 0))]
        cells[pos] = w
        pos, q = pos + d, p
    assert q == 0 and [cells.get(i, 0) for i in range(pos)] == [0, 0] + PATTERN
    assert all(cells.get(i, 0) == 0 for i in range(pos, pos + 12))
    out = []
    for i, (pos, q, cells) in enumerate(steps):
        low = min([p for p, _, _ in steps[i:]] + [2])  # the next period starts at 2
        hi = max(k for k, v in list(cells.items()) + [(pos, 1)] if v or k == pos)
        left = [cells.get(k, 0) for k in range(low, pos)]
        right = [cells.get(k, 0) for k in range(pos + 1, hi + 1)]
        out.append((left, q, cells.get(pos, 0), right))
    return out


def table(rows):
    return "/".join(",".join(map(str, r)) for r in rows)


def left(shapes):
    """The longest suffix of the word read that begins one of the shapes'
    left words; state 0 is the blank half-tape, state 1 no such suffix."""
    words = {tuple(l) for l, _, _, _ in shapes}
    prefixes = sorted({w[:i] for w in words for i in range(1, len(w) + 1)}, key=lambda w: (len(w), w))
    index = {w: i + 2 for i, w in enumerate(prefixes)}

    def go(w, x):
        w = w + (x,)
        while w and w not in index:
            w = w[1:]
        return index[w] if w else None

    rows = [[0 if x == 0 else go((), x) or 1 for x in range(3)], [go((), x) or 1 for x in range(3)]]
    for w in prefixes:
        rows.append([go(w, x) or 1 for x in range(3)])
    return rows


def right(shapes):
    """The right half-tape exactly, read from its far end; the last state is
    every half-tape the cycle does not have."""
    words = {tuple(reversed(r)) for _, _, _, r in shapes}
    prefixes = sorted({w[:i] for w in words for i in range(len(w) + 1)}, key=lambda w: (len(w), w))
    index = {w: i for i, w in enumerate(prefixes)}
    sink = len(prefixes)
    rows = []
    for w in prefixes:
        rows.append([0 if (not w and x == 0) else index.get(w + (x,), sink) for x in range(3)])
    rows.append([sink] * 3)
    return rows


if __name__ == "__main__":
    shapes = orbit()
    if len(sys.argv) > 1:
        for l, q, s, r in shapes:
            print("".join(map(str, l)), "AB"[q] + f"[{s}]", "".join(map(str, r)))
    else:
        print(table(left(shapes)))
        print(table(right(shapes)))
