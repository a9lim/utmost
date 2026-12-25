"""Check a frontier count for `---2LB1RB_1LB2RB0RA` and print it as Lean.

    python3 emit_descent.py LEFT RIGHT

LEFT and RIGHT are the side automata written by `shrink` (tables in the
syntax of `docket --lprod`), and LEFT.g the values of g it wrote next to
them.  The right state that every symbol sends to itself stands for the
half-tapes with a 0 inside; g is set above everything there.

The check is the one `Utmost.Descent.check` makes: g does not rise along
any class transition and falls along every one from a frontier class
(left half-tape not blank, B on a blank, right half-tape blank).  When it
passes, the definitions of the automata and of g are printed, packed into
hexadecimal numbers: 6 bits a table entry at index `state * 3 + symbol`, 4
bits a value of g at index `((a * 2 + q) * 3 + s) * kR + b`.
"""
import sys

T = {(0, 1): (2, "L", 1), (0, 2): (1, "R", 1),
     (1, 0): (1, "L", 1), (1, 1): (2, "R", 1), (1, 2): (0, "R", 0)}
DIGITS = "0123456789abcdefghijklmnopqrstuvwxyz"


def table(path):
    return [[int(v) for v in st.split(",")] for st in open(path).read().strip().split("/")]


def main():
    dl, dr = table(sys.argv[1]), table(sys.argv[2])
    kl, kr = len(dl), len(dr)
    rows = open(sys.argv[1] + ".g").read().split()
    g = [[DIGITS.index(ch) for ch in row] for row in rows]
    assert len(g) == kl and all(len(r) == 6 * kr for r in g)
    junk = [b for b in range(1, kr) if dr[b] == [b, b, b]]
    top = max(max(r) for r in g) + 1
    for z in junk:
        for a in range(kl):
            for qs in range(6):
                g[a][qs * kr + z] = top
    assert top < 16 and kl <= 64 and kr <= 64

    def val(a, q, s, b):
        return g[a][(q * 3 + s) * kr + b]

    def frontier(a, q, s, b):
        return a != 0 and q == 1 and s == 0 and b == 0

    # state 0 on blank half-tapes and nowhere else
    for d in (dl, dr):
        for st, row in enumerate(d):
            for x in range(3):
                assert (row[x] == 0) == (st == 0 and x == 0)
    bad = 0
    for (q, s), (w, d, q2) in T.items():
        if d == "R":
            for a in range(kl):
                for b2 in range(kr):
                    for x in range(3):
                        b = dr[b2][x]
                        src, tgt = val(a, q, s, b), val(dl[a][w], q2, x, b2)
                        bad += not (tgt < src if frontier(a, q, s, b) else tgt <= src)
        else:
            for a2 in range(kl):
                for x in range(3):
                    a = dl[a2][x]
                    for b in range(kr):
                        src, tgt = val(a, q, s, b), val(a2, q2, x, dr[b][w])
                        bad += not (tgt < src if frontier(a, q, s, b) else tgt <= src)
    if bad:
        sys.exit(f"{bad} class transitions fail")
    print(f"-- {kl} x {kr} side states, {kl * 6 * kr} classes, g at most {top}", file=sys.stderr)

    def pack(d):
        n = 0
        for st, row in enumerate(d):
            for x in range(3):
                n |= row[x] << (6 * (st * 3 + x))
        return hex(n)

    gp = 0
    for a in range(kl):
        for i in range(6 * kr):
            gp |= g[a][i] << (4 * (a * 6 * kr + i))
    print(f"""def sides : Mitm where
  kL := {kl}
  kR := {kr}
  dL := fun a x => ({pack(dl)} >>> (6 * (a * 3 + x))) % 64
  dR := fun b x => ({pack(dr)} >>> (6 * (b * 3 + x))) % 64
  nonhalt := fun a q s b => atFrontier (Nat.beq a 0) q s (Nat.beq b 0)

def count (a q s b : Nat) : Nat :=
  ({hex(gp)} >>> (4 * (((a * 2 + q) * 3 + s) * {kr} + b))) % 16""")


main()
