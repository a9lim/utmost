"""Check prior-art positional tables found by the 2026-12-28 search.

Each check runs the table from its stated input encoding for n = 1 .. N,
records the milestone configurations (the stated rest form, decoded back
to a number), and compares them with the Collatz orbit, then reports where
it halts. Prints one line per machine.
"""
import sys
from sim import parse, run, collatz_T, collatz_U, orbit

N = int(sys.argv[1]) if len(sys.argv) > 1 else 300


def pairs_lsb(n, p=0):
    """n's bits LSB first, each bit b as the cells 1 b, from cell p."""
    t, i = {}, p
    while n:
        t[i] = 1
        if n & 1:
            t[i + 1] = 1
        i += 2
        n >>= 1
    return t


def decode_pairs(tape, pos):
    """If the tape is exactly pairs_lsb(v, pos) for some v >= 1, return v."""
    cells = sorted(tape)
    if not cells or cells[0] != pos:
        return None
    v, i, b = 0, pos, 0
    while tape.get(i, 0) == 1:
        if tape.get(i + 1, 0):
            v |= 1 << b
        b += 1
        i += 2
    if any(c >= i for c in cells) or v == 0:
        return None
    if pairs_lsb(v, pos) != tape:
        return None
    return v


def check_e12():
    spec = "1RH0RK_0RA1RC_0RB1RD_1RH1RE_1RB0RF_1RB1RG_0RD1RF_1LI1LI_0RK1LJ_0LI1LI_0RA0RL_0LZ1RG"
    tab, m, k = parse(spec)
    bad = 0
    tot = 0
    for n in range(1, N + 1):
        def watch(tape, pos, q, t):
            if q == 0:
                return decode_pairs(tape, pos)
        st, steps, tape, pos, q, marks = run(tab, pairs_lsb(n), 0, 0, 10 ** 7, watch)
        want = orbit(n)
        tot += steps
        if st != "halt" or marks != want or tape:
            bad += 1
            if bad < 4:
                print("  e12 n=%d %s marks=%s want=%s" % (n, st, marks[:8], want[:8]))
    print("Mira evaluator12 (12, 2): n = 1..%d, milestones = T-orbit and halt on blank tape: %s (%d steps)"
          % (N, "ok" if not bad else "%d bad" % bad, tot))


def ternary_msd(v, syms, p=0):
    """v in ternary MSD first from cell p, digit d -> syms[d]; v = 0 -> empty."""
    ds = []
    while v:
        ds.append(v % 3)
        v //= 3
    ds.reverse()
    return {p + i: syms[d] for i, d in enumerate(ds) if syms[d]}, len(ds)


def check_michel_m1():
    # b 0 1 2 = symbols 0 1 2 3; states A B C. The value is n in ternary,
    # MSB left; milestone: A on the leading digit of a number (leading zeros
    # allowed). Michel's T(2n) = n, T(2n+1) = 3n + 2.
    spec = "0LC1RA1RB2RA_3LC2RB3RA3RB_0RA1LC2LC3LC"
    tab, m, k = parse(spec)
    bad = 0
    for n in range(1, N + 1):
        t, L = ternary_msd(n, [1, 2, 3])
        seen = []

        def watch(tape, pos, q, t):
            if q == 0 and tape.get(pos - 1, 0) == 0:
                # read the number from pos rightwards
                v, i = 0, pos
                while tape.get(i, 0) in (1, 2, 3):
                    v = 3 * v + tape[i] - 1
                    i += 1
                if all(c < i and c >= pos for c in tape):
                    return v
        st, steps, tape, pos, q, marks = run(tab, t, 0, 0, 20000, watch)
        # compress repeats
        ms = [x for j, x in enumerate(marks) if j == 0 or x != marks[j - 1]]
        want = orbit(n)
        if ms[:len(want)] != want:
            bad += 1
            if bad < 4:
                print("  M1 n=%d marks=%s want=%s" % (n, ms[:10], want[:10]))
    print("Michel M1 (3, 4) ternary, no halt: milestones follow the T-orbit for n = 1..%d: %s"
          % (N, "ok" if not bad else "%d bad" % bad))


check_e12()
check_michel_m1()


def check_wcdig44():
    # u/WeCanDoItGuys, r/Collatz 2025-08-04 (via Grok's reading of the
    # search index): 4 x 4, base 3, symbols _ 0 1 2 = 0 1 2 3, start in A on
    # the MSD of n. Edited version (A on blank = _LD).
    spec = "0LD1RA1RB2RA_3LD2RB3RA3RB_0RA1LC2LC3LC_0RZ1LD2LC3LC"
    tab, m, k = parse(spec)
    bad, worst, halts_at = 0, 0, {}
    for n in range(1, N + 1):
        t, L = ternary_msd(n, [1, 2, 3])

        def watch(tape, pos, q, t):
            if q == 0 and tape.get(pos - 1, 0) == 0:
                v, i = 0, pos
                while tape.get(i, 0) in (1, 2, 3):
                    v = 3 * v + tape[i] - 1
                    i += 1
                if all(pos <= c < i for c in tape):
                    return v
        st, steps, tape, pos, q, marks = run(tab, t, 0, 0, 10 ** 6, watch)
        ms = [x for j, x in enumerate(marks) if j == 0 or x != marks[j - 1]]
        want = orbit(n)
        # it may stop at 2 (the orbit's value before 1)
        ok = st == "halt" and (ms == want or ms == want[:-1])
        if not ok:
            bad += 1
            if bad < 4:
                print("  44 n=%d %s marks=%s want=%s" % (n, st, ms[:10], want[:10]))
        halts_at[ms[-1] if ms else None] = halts_at.get(ms[-1] if ms else None, 0) + 1
    print("WeCanDoItGuys (4, 4) ternary: n = 1..%d, rest forms = T-orbit, halts after the last: %s; last rest value counts %s"
          % (N, "ok" if not bad else "%d bad" % bad, halts_at))


check_wcdig44()


def check_wcdig63():
    # u/WeCanDoItGuys's binary 6 x 3 (edited, with the optional _LC), in our
    # numbering: blank 0, bits 0 1 = symbols 1 2; start A on the MSB of n.
    spec = "0LB1RA2RA_1RZ0LB0LC_2RZ1LE2LF_0RA1LD2LE_2RA2LD1LF_1LE1LE2LF"
    tab, m, k = parse(spec)
    bad = 0
    for n in range(1, N + 1):
        bits = bin(n)[2:]
        t = {i: 1 + int(b) for i, b in enumerate(bits)}

        def watch(tape, pos, q, tt):
            # B on the last digit of a digit-only tape whose MSB is a 1
            # (A sweeps right; B erases trailing zeros and starts 3k+2)
            if q != 1 or not tape:
                return None
            lo, hi = min(tape), max(tape)
            if pos != hi or tape[lo] != 2 or len(tape) != hi - lo + 1:
                return None
            v = 0
            for i in range(lo, hi + 1):
                v = 2 * v + tape[i] - 1
            return v
        st, steps, tape, pos, q, marks = run(tab, t, 0, 0, 10 ** 6, watch)
        ms = [x for j, x in enumerate(marks) if j == 0 or x != marks[j - 1]]
        want = orbit(n)
        if st != "halt" or not (ms == want or ms == want[:-1]):
            bad += 1
            if bad < 4:
                print("  63 n=%d %s marks=%s want=%s" % (n, st, ms[:10], want[:10]))
    print("WeCanDoItGuys (6, 3) binary: n = 1..%d, rest forms = T-orbit (to 1 or 2), then halts: %s"
          % (N, "ok" if not bad else "%d bad" % bad))


check_wcdig63()
