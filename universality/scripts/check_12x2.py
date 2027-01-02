"""Cross-check the 12-state binary table against its guarded parity queue."""

from check_paired import Table, check_tiles, randomized, run, word

SPEC = "1RC1RB_0RF0RA_1RE1RD_1RB1RC_0LK0RH_0RG0LK_---1LE_0RI1RH_0RJ1RI_0RL1RH_0LL1LK_0RA1LK"
TABLE = Table(SPEC, ("011111111", "0111111"), "D")


def main():
    cs = "Q" + "D" * 15
    assert word(cs, "110101") == "0101111111111111111111111111111100110101"
    i, data, steps, seen = run(TABLE, cs, "110101", 17)
    assert (i, data, steps, len(seen)) == (15, "", 1623, 24)
    assert run(TABLE, cs, "1101", 17)[2] == 1105
    halves = ("00101101", "10111000")
    tiles = [a + b for a in halves for b in halves]
    positions = [32, 39, 96, 103]
    first = [11, 20, 21, 22, 23, 27, 28, 29, 30, 36, 37, 38, 39, 43, 44, 45]
    last = [
        [46, 50, 51, 52, 53, 59, 60, 61, 62, 66, 67, 68, 69, 75, 76, 77],
        [46, 50, 51, 52, 53, 59, 60, 61, 66, 67, 68, 75, 84, 85, 91, 100],
        [50, 51, 52, 59, 66, 67, 75, 84, 91, 100, 101, 102, 103, 107, 108, 109],
        [50, 51, 52, 59, 66, 67, 75, 84, 85, 86, 87, 91, 100, 101, 107, 114],
    ]
    check_tiles(TABLE, tiles, positions, first, last)
    randomized(TABLE)


if __name__ == "__main__":
    main()
