# (4, 2): H4 and H1, the end-of-tape hypotheses by hand (2026-12-28)

The rounds lane, after the halters lane (`4x2-halters.md` §1–3). Two holes of group N
decide with a rank once the configurations at both ends of the tape are exempt, and what
is left is a proof that those configurations halt:

| name | machine | exemption that ranks |
|---|---|---|
| H4 | `0LB---_1LC1LB_1RD0RD_1LA1RC` | `B:[0].*` + `D:.*[0]` (5 levels, 2x2 side states, 0.1 s) |
| H1 | `---0LB_1LC1LB_1RD0RA_1LB0RC` | `A:[1].*` + `C:.*[0]` |

(`decidability/targets/4x2-rounds.md` is an older lane's note on the rounds bouncers, so
this one has its own name.) Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/rounds2/`.

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean], [open], [dead].

## Collatz watch

(none met)

## Log

### 1. H4's round as a macro on (L, j, R) [hand] [ran]

A: 0 → 0LB, 1 halts. B: 0 → 1LC, 1 → 1LB. C: 0 → 1RD, 1 → 0RD. D: 0 → 1LA, 1 → 1RC.
From `B` at `b` (the halters lane's `h4macro.py`): `B` walks left over 1s to the first 0 at
`r`, writes 1 there, `C` toggles `r - 1`; then `D` and `C` alternate to the right, `D`
on the cells `r + 2i` (which must hold 1; the first 0 at `p = r + 2k` gets a 1) and `C`
toggling the cells between. The run halts if `p - 1` now holds 1, and otherwise the next
round starts with `B` at `p - 2`.

After the first round the tape at a round's start is always `L 0 1^j R` with `B` on the
last cell of `L` (a 1) and `R` empty or starting with 0. Let `d = b - r` (the 1s `B` walks).

- **Zigzag** (`d` odd): `L = Z a 0 1^d` becomes `Z ā (10)^((d-1)/2) 1`, and `j` grows by 1.
  `B` moves one cell left; the cell it leaves joins the block.
- **Sweep** (`d` even): the sweep runs through the block. With `j` even it stops at the
  first cell of `R`, and `L` becomes `Z ā (10)^(d/2) 1 1 (10)^((j-2)/2) 1`, `j = 1` plus
  the 1s leading `R`. With `j` odd it goes on into `R` (D-cells must be 1, C-cells
  toggled); with `R` empty that means a halt.

So once a sweep has reached the right end (`R` empty), `R` stays empty, every later sweep is
a right-frontier visit or the halt, and the run halts at the first zigzag phase (rounds
between sweeps) of even length.

In coordinates `δ_k = u_k ⊕ u_(k+1)` on the reversed left word `u` (`u_0` the head's cell;
`δ` marks where `u` alternates), with `R` empty (`delta.py`, checked against the macro on
every `L` up to 12 cells):

- Z (`c` even): `0^c 1 a e τ → 1^c a ē τ`, `j + 1`;
- S (`c` odd, `j` even): `0^c 1 a e τ → 1^(j-2) 0 0 1^(c+1) a ē τ`, `j = 1`; `j` odd halts.

### 2. What the runs look like [ran]

Exhaustive over every `B` start of up to 20 cells (`allB.c`): at most 10 right-frontier
and 8 left-frontier visits, at most 143 rounds (linear growth, about 7 rounds a cell). With
`R` empty from the start (`allL.c`, every `L` up to 24 cells): at most 9 right visits.
Random starts up to 1000 cells (`leftfirst.c`): at most 7 left visits, all before the first
right visit, and at most 9 right visits.

- **Phase I** (`R` not yet empty): with a short `L` the zigzag reaches the left end every
  phase (left visits in runs `[0]1 0 1^j`, `[0]11 0 1^j`, `[0]111 0 1^j`), the block grows
  and the sweeps eat `R`. Once a sweep has turned a long block into alternating material in
  `L`, the zigzag stops reaching the left end.
- **Phase II** (`R` empty): on alternating material the zigzag sweeps every five rounds
  (`δ = 1^k`: Z Z Z Z Z S). After a sweep with a long block the phases go 5, then 7 + 5 = 12,
  an even phase: the halt. A run survives only while the long phase `z` is at most about 13
  (so the leftover alternating run `1^(z-7)` is short enough for the zigzag to reach the
  defect behind it), and `z` grows from cycle to cycle (9, 11, 17 in the worst start of 13
  cells), which is what bounds the right visits.

The right-visit count, as a function of `L`, is not regular in any small way: prefixes of
`L` distinguished by suffixes of up to 8 cells number 16, 63, 243, 782, 1829 at prefix
lengths 4 to 12 (`nerode.c`), and no suffix of up to 14 cells determines it (`sufdet.c`).
So a Descent count over classes has to bound the visits more cleverly than by computing them.

### 3. Window automata, larger near windows [dead]

`fcount B 1 J 1 3` (far 1, near J on the left) for J = 6, 8, 10, 12: one bad component each,
growing with J (8,495 to 537,065 classes). `dcheck.c` (any automata from a file, marks only
`B:[0]` and `D:[0]`, prints a cycle): with windows 1/4 and 1/2 the cycle alternates left and
right visits on a tape longer than the window, where the abstraction re-chooses the middle.
A real run that crosses the whole tape needs it transparent to the zigzag (left) or to the
sweep (right), and that is what the side automata would have to know.

### 4. H4 with `R` empty: a ladder on the block length [ran] [hand]

`dphase2.py`, phases from `δ = 1^m 0 0 1^n ρ` (the state right after a sweep with block
`J = m + 2`; `ρ` unknown, a phase that reads it is reported as reaching it):

- `m ≥ 13`: phases 5 then 12 whatever `n` and `ρ` are, so the run halts (one more right
  visit, at the 5). So after any sweep with `J ≥ 16` the run halts within two phases, having
  read only the first 22 or so cells of `δ`.
- `m ≤ 12`: the next phase or the one after reaches `ρ`.

So a run keeps going only while each sweep's block is at most 14, and a phase reaching `ρ`
has first eaten the inserted material, so its length (the next block) exceeds the previous
one. In the worst start of 13 cells the long phases go 9, 11, 17, then 5 and the halt; the
processed length `P` at each phase start grows by (depth gained) + 1 a phase
(`touched2.py`: `(z, P, gained)` = (9, 8, 5), (5, 14, 0), (11, 15, 4), (5, 20, 0),
(17, 21, 2), (5, 24, 0), (12, 25, 0)). That is the shape of a bound on right visits, a
ladder of at most about seven rungs, but turning it into a count over side automata needs the
structure of the processed material, about 30 cells deep, and a Descent check over automata
that size would be far beyond what a kernel check can carry (the halters lane's 18.9M classes
already were).
