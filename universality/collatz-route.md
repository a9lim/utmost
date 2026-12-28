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

## 4. Why the cheap program forces a queue **[hand]**

The frontier machines get their program from ais523's prefix-XOR register:
about six entries, no pointer, no restore, and a command stream that is
periodic and does not depend on the data. Everything below the old 2-tag
antichain rests on that register, so a non-tag system has to be one that a
periodic, non-rewindable command stream can drive.

- **What it gives a counter.** Consuming a unary counter `x` while the
  register runs one command per unit adds to another counter the sum of a
  window of `x` commands: `(E/P)·x` plus a term bounded by the residues. Every
  such pass has one slope, fixed by the program's densities. Variable slope
  then has to come from one of three places:
  1. **rewinding** (go back to the same block once per unit): a pointer and
     a restore, the 2-tag index and the GCF copy, which is what the register
     exists to avoid;
  2. **engine modes**: the command met at the end of a pass picks one of a
     few hard-wired multipliers for the next pass. This does give
     residue-dependent slopes, but the state `p mod P` is advanced by the
     counter itself, so the simulated machine's state and the counter's
     residue get mixed; keeping them apart needs the counter in units of a
     large `S`, a "skip to the next marker" for jumps, and several opcode
     bits decoded per instruction. I sketched one such system that is
     universal (three counters, two marker kinds, skip on zero, the
     standard transit trick for "go to state `t`"); its engine is several
     carry states per multiplier or per opcode, well over the ~14 entries of
     the queue engines;
  3. **typed data**: the data itself remembers which block each unit
     belongs to, which is a queue, which is a tag system.
- **Counters cannot hold control.** A tag system's word is ordered, so it
  stores the future of the control flow: which appendant meets which bit.
  A tuple of counters stores only sizes, so the control has to live in a
  pointer (rewinding) or in residues (modes), and both cost entries the
  queue does not.

So with this register as the program, "non-tag" means "a tag system with
counters bolted on", and the counters are the expensive part.

## 5. Tag systems are already Conway arithmetic, done locally **[hand]**

- Cocke–Minsky words hold the two halves of a tape in unary, and one pass of
  the 2-tag system doubles, halves or keeps them: the classical TM-to-tag
  chain is a generalized Collatz iteration on two counters.
- In a GCF the slope depends on the residue of the whole number, so the
  machine must finish a pass before it knows how to copy. In a tag system
  each symbol carries its own production, so the slope is decided symbol by
  symbol, and one pass does both jobs.
- The residue part of the Collatz picture is already in the frontier
  machines: the register is a counter mod `2^k` whose orbit is the program
  (Grill Tag's runs), and Genera Tag is a tag system whose symbols advance a
  position mod `m` by their widths.

The Collatz machines are tiny because the system is hard-wired and tiny: the
unary `3x + 1` machines run De Mol's three-symbol 2-tag system
(`a → bc, b → a, c → aaa`) in effect, "take two cells off the left, put one
or three on the right". What a UTM adds to that is the program, and the
register is the cheapest program known.

## 6. The halting systems at `(7, 3)` and `(3, 7)`, seen as counters

The one place where the Collatz view says something new is the universality
question for the 20-instruction-and-halt tables of `after-14x2.md`.

- **Strict Grill Tag** (`SF`, `SG37`). `strict-device.md` shows twins merge
  and the state that survives is `(p, T, V) → (p + T, 2W + V, W)`, with `W`
  the live sum over the window: a two-counter map with *one* linear part
  `[[2K/P, 1], [K/P, 0]]` for every residue, plus bounded corrections and a
  halting predicate. A universality proof would have to be a universality
  theorem for a single-matrix GCF. None is known. One-slope maps are the
  family of Mahler's 3/2 problem and of Michel's Collatz-like machines
  (section 0), where nobody can decide halting and nobody has encoded a
  computation either. My guess **[speculation]** is that strict Grill Tag is
  not universal: a one-slope map reads the initial value's expansion in a
  rational base, and the non-halting set has measure zero in the m-adic
  integers, with no mechanism visible that would put a computation into
  which integers lie on it.
- **`N0`** has a clean generation form **[ran]**
  (`scripts/collatz/n0form.py`, 3,221 generations and 2,542 halts on random
  programs and queues, exact). One pass over a queue `q` of length `L` at
  pointer `p` writes

      concat over i of  ("0" if q[i] == 1 else "")  +  "1" * k[p + i]

  and halts iff some `q[i] = 1` meets `k[p + i] = 0`. So the 1s of the next
  queue are the runs unfolded, its 0s mark where the old queue had 1s, and
  every 0 written is followed by a 1. Read as numbers (`0 1^c` blocks), a
  block `c` consumes `c + 1` runs and writes `c` blocks whose sizes are the
  runs at its 1s, the last one absorbing the run of the next block's 0. That
  is the shape of `N1`'s number form: the data decides counts and
  alignments, the program supplies every value. Halting is "every zero run
  sits on a 0 of the queue". At the cell level the bit queue is
  `1 → (0 1)^k`, `0 → 1^k`, so `N0` differs only in writing one 0 for a 1
  where the bit queue writes `k`, and the two agree whenever every 1 is read
  at a run of exactly one (the mirror of `N1`'s condition on 0s,
  `after-14x2.md` 3.3). Unlike strict Grill Tag, a one-cell shift of a cut
  is multiplied by the run it crosses, not halved, so `N0` expands
  differences instead of merging them. Left to the `(7, 3)` lane; I did not
  try a translation into it.
