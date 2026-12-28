# Non-tag universal systems as a route to the frontier

2026-12-28. Lane: universal systems that are not tag systems (generalized
Collatz functions, FRACTRAN, counter machines, Post canonical systems) as a
route to `(12, 2)`, `(7, 3)`, `(5, 4)`, `(3, 7)`, `(2, 12)` or below.

Marks: **[ran]** checked by a script under `scripts/collatz/`; **[hand]**
argued by hand; **[read]** from a source opened here; **[open]**.

## Log (appended as work proceeds)

- Start. Read AGENTS.md, STATUS.md (Track 2), universality/README.md,
  paradigms/README.md, design.md 3.7 (a single streaming pass over a cyclic
  program gives `U floor(n/m) + c(n mod m)`, one slope for every residue).
- Literature pulled into `collatz-lit/` (not committed as PDFs): Schroeder,
  *Universal computation with 144 residue classes* (2026-09-28, Zenodo
  10.5281/zenodo.23018009, with a Lean 4 proof), and Lagarias's annotated
  3x+1 bibliography II (arXiv math/0608208) for Kurtz–Simon, Lehtonen,
  Margenstern and Michel. **[read]**
  - Smallest known universal generalized Collatz function (GCF): modulus
    **144**, 140 working rows, coefficients up to **524,261**, halting rows
    43 and 139 (Schroeder). Before it, Kaščák 1992: modulus 396. Both are
    compiled from a fixed universal register machine (Gregušová–Korec's
    32-instruction reduction; seven interpreter registers).
  - Lehtonen 2008: `x/2` on evens and `3x + t` (`t` in −9..9) on odd `x` in
    recursive sets `A_t` — not residue classes, so not a GCF and no help
    for a machine.
  - Michel 2004: the Collatz-like machines on the decidable side all iterate
    *one-slope* maps, e.g. the `(2, 4)` one iterates
    `g(3k + r, b) = (5k + c, b')`, slope 5/3 on every branch.

## 1. Hard-wiring a universal GCF: dead by size **[hand]**

A machine that iterates one fixed universal GCF needs that GCF's behaviour in
its table. Two counts, either enough:

- **Branches.** Schroeder's table has 140 working residue classes with 140
  different affine rules. A machine that decides `n mod 144` from its states
  (unary input: a mod-144 counter) needs 144 states; one that counts on the
  tape is an interpreter with the table on the tape (section 2), not a
  hard-wired machine.
- **Description length.** A `(7, 3)` table has 21 entries of
  `3 · 2 · 7 + 1 = 43` kinds, at most `43^21 ≈ 2^114` tables. So a hard-wired
  universal GCF would have to be describable in about 114 bits. The known
  ones are compiled from a 32-instruction register machine, several hundred
  bits before the compile. A GCF that small would be a small UTM by another
  name, and the GCFs small enough to fit are the modulus-2 and modulus-3 maps
  of the `3x + 1` kind, whose halting problem nobody can decide or prove
  undecidable.

So the only Collatz route that is not "solve a Collatz-type problem" is an
interpreter with the table on the tape. Its universality is then
unconditional: the encoder writes Schroeder's table (or Conway's GCF for the
given machine) and the starting integer.

## 2. Interpreting a GCF with the table on the tape **[hand]**

Normal form: `g(mk + r) = A_r k + B_r`, or halt on a halt row. In unary:

1. **divmod**: walk a pointer through the `m` rows, one row per unit of
   `n`, counting the wraps (`k`) and ending on row `r`;
2. **multiply**: `A_r k + B_r` units, which is a copy of row `r`'s `A` block
   once per unit of `k` and of its `B` block once.

**Why two phases.** A single pass that consumes `n` while walking a cyclic
program can only emit, per unit, an amount fixed by the unit's position in
the cycle. The total is `U ⌊n/m⌋ + c(n mod m)` with one slope `U/m` for every
residue (design.md 3.7). Universality needs the slope to depend on `r`, and
`r` is known only when `n` is used up. So the step needs the result of a full
pass before it can start the copy, and the copy has to go back to row `r` once
per unit of `k`: a pointer and a restore.

A design worked out to the entry (15 states, 12 symbols: `_ | ! ; ? ] u X h
1 x k`): divmod takes six states (advance, wrap, turn at the left end, two
consume states for "unit" and "unit after a wrap", return), multiply takes
seven (find a `k`, find a unit of the row, carry, return, restore, switch
to the `B` block, find the bar), and the reset is the wrap. About 100
entries, most of them states crossing ten kinds of cell. Even with every
crossing state cut to the minimum the step has at least six distinct trips
(out and back for divmod, a wrap signal, out and back for the copy, a
restore), against three in Grill Tag, so I put a floor around 35–40 entries.
Not built: nothing it could show changes the order of magnitude.

FRACTRAN is worse: each fraction is a divmod by `q`, then a multiply by `p`
or a restore, and the scan restarts after each success.

## 3. Counter machines with the program on the tape **[hand]**

A Minsky machine on the tape (counters at the two ends, program between)
needs: fetch at the program counter, carry the opcode to a counter (four
kinds, or two kinds and a direction), return with the zero test, move the
program counter by a unary offset (an index shuttle, out and back, and its
restore). That is the 2-tag UTM's index-copy-restore plus an execute step, so
it costs at least what Rogozhin's and Kudlek–Rogozhin's 2-tag machines cost:
the old antichain `(2, 18)` … `(15, 2)`, 24–36 entries. No room for a new
cell there.
