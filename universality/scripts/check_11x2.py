"""Cross-check the 11-state binary table against its guarded parity queue."""

from check_paired import Table, check_tiles, randomized, run, word

SPEC = "1RC1RB_0RF0RA_1RE1RD_1RB1RC_---0RG_0LJ0LJ_0RH1RG_0RI1RH_0RD1RG_0LK1LJ_0RA1LJ"
TABLE = Table(SPEC, ("011111", "0111"), "Q")


def main():
    cs = "Q" + "D" * 15
    assert word(cs, "110101") == "0101111111111111111111111111111100110101"
    i, data, steps, seen = run(TABLE, cs, "110101", 17)
    assert (i, data, steps, len(seen)) == (16, "", 1729, 22)
    assert run(TABLE, cs, "1101", 17)[2] == 1709
    assert run(TABLE, "D", "", 16)[2] is None
    assert run(TABLE, "D" * 15 + "Q", "", 16)[0] == 15
    tiles = [
        "100010010001001000100110",
        "100010010001001101100000",
        "100110100100000000100110",
        "100110100100000101100000",
    ]
    positions = [53, 59, 107, 113]
    first = [2, 3, 6, 12, 13, 14, 18, 19, 20, 24, 28, 29, 30, 34, 35, 36, 40, 44, 45, 46, 50, 51, 56, 57]
    last = [
        [58, 59, 62, 66, 67, 68, 72, 73, 74, 78, 82, 83, 84, 88, 89, 90, 94, 100, 101, 110, 116, 117, 120, 121],
        [58, 59, 62, 66, 67, 68, 72, 73, 74, 78, 82, 83, 84, 88, 89, 94, 95, 96, 100, 101, 104, 110, 116, 120],
        [58, 59, 62, 63, 66, 67, 68, 69, 72, 73, 74, 78, 82, 88, 94, 100, 104, 110, 111, 112, 116, 117, 120, 121],
        [58, 59, 62, 63, 66, 67, 68, 69, 72, 73, 74, 78, 82, 88, 94, 95, 96, 97, 100, 101, 104, 110, 116, 120],
    ]
    check_tiles(TABLE, tiles, positions, first, last)
    randomized(TABLE)


if __name__ == "__main__":
    main()
