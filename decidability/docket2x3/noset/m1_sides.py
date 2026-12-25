"""Side automata for the closed set of `---1LA1RB_2RB2LB1RA`, written out.

Left: the words the left cycler leaves behind it, exactly, before blanks:
nothing, `1`..`1111`, `2`, `21`..`211111`; everything else is one state.
Right: whether the half-tape is blank, and otherwise how it begins at the
head, as `2^i 1^j` with `i <= 5` and `j` as far as the cycle looks.

Prints the two tables in the form `examples/docket.rs` reads.
"""


def table(rows):
    return "/".join(",".join(map(str, r)) for r in rows)


def left():
    # 0 blank, 1..4 = 1^1..1^4, 5..10 = 2 1^0..2 1^5, 11 other
    S = 11
    rows = [[0, 1, 5]]
    for i in range(1, 5):
        rows.append([S, i + 1 if i < 4 else S, S])
    for i in range(0, 6):
        rows.append([S, 6 + i if i < 5 else S, S])
    rows.append([S, S, S])
    return rows


def right():
    names = ["blank", "other"] + [("J", j) for j in range(1, 7)]
    names += [("T1", j) for j in (1, 2, 3, 5)] + [("T2", j) for j in (1, 2, 3)] + [("T3", j) for j in (1, 2)]
    names += [("T4", 1), ("T5", 1)]
    idx = {n: i for i, n in enumerate(names)}
    O, J1 = idx["other"], idx[("J", 1)]

    def t1(j):
        return idx[("T1", 5 if j >= 5 else 3 if j >= 3 else j)]

    rows = []
    for n in names:
        if n == "blank":
            rows.append([0, J1, O])
        elif n == "other":
            rows.append([O, J1, O])
        elif n[0] == "J":
            j = n[1]
            rows.append([O, idx[("J", min(j + 1, 6))], t1(j)])
        elif n[0] == "T1":
            rows.append([O, J1, idx[("T2", min(n[1], 3))]])
        elif n[0] == "T2":
            rows.append([O, J1, idx[("T3", min(n[1], 2))]])
        elif n[0] == "T3":
            rows.append([O, J1, idx[("T4", 1)]])
        elif n[0] == "T4":
            rows.append([O, J1, idx[("T5", 1)]])
        else:
            rows.append([O, J1, O])
    return rows


if __name__ == "__main__":
    print(table(left()))
    print(table(right()))
