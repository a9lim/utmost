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

### 5. H4 with `R` empty as a word system; what the automata miss [ran] [hand] [dead]

In δ-coordinates (§1) the `R`-empty run is a rewriting system on one word with a counter,
and it reads cleanly in *phases*: after a sweep `j = 1`, each `Z` adds 1, and the phase ends
at the first `c` odd, as a sweep if `j` is even and as the halt if odd. So with `z` the
number of `Z`s in a phase, a phase with `z` odd is a right visit with block `J = z + 1`,
and the run halts at its first phase with `z` even. `Z` shortens the read part of `δ` by
one cell and `S` lengthens it by `z + 1`, so each phase nets one cell. On a long block of
1s (`δ = 1^k X`) a phase is `Z0 Z0 Z2 Z0 Z0` (z = 5, `J = 6`) eating six 1s; the next phase
eats the inserted `1^4 0 0 1 1` and three more in 7 `Z`s, then five more: 12, the halt.
That is the ladder's top rung by hand.

- Adversarial junk (`adv.py B`: the `δ` word unknown, each cell chosen when first read,
  every choice followed): most right visits 2, 4, 8, 8, 8, 8 for budgets 8, 12, 16, 20, 26,
  32 cells (32 in 65 s); the tree does not close (1.2M live leaves at 26), because a long
  `Z` phase can go on reading junk, but no branch of up to 32 junk cells has a ninth sweep.
- As a finite graph over (unread prefix, `j`), with `j` capped at 15 (past it the ladder
  gives at most two more sweeps): not finite as it stands, since a run of 0s in `δ` keeps the
  prefix growing (200,000 states, prefixes to 3,578). Finite would need runs of 0s and 1s
  written symbolically, long 1-runs eaten six at a time as above.
- **Correction to §2:** a left visit after a right visit does happen. `rvnolv.c` starts
  from the configuration a sweep leaves, `B` on the last cell of `L` with `0 1` to its right,
  for every `L` up to 24 cells: right visits 9 / 9 / 9 / 9 / 7 / 6 with 0 to 5 left visits
  in the same run. Random long starts (`leftfirst.c`) never showed it because the junk deep in
  `L` is never reached. So the alternation in §3's cycles is real for short `L`, only not for
  ever.
- **Stretch automata [dead].** The bounce lane's `bdom.py` sides (alternating stretches, the
  last few lengths exact then by parity, a wall flag) through `UTMOST_RANK_SIDES`, `--sweep`,
  no exemption, 60 s each: `1.3.f`, `2.1.f`, `1.2` leave 42 transitions for H4 (50 for H1).
  As Descent automata (`dcheck.c`, marks `B:L,D:R`): `1.3.f`, `2.2.f`, `3.2.f`, `2.4.f`,
  `3.3.f` (16 to 406 states a side) each leave one bad component (102,037 classes of 362,952
  at `3.2.f`), its cycle a left visit, a right visit and a step `B:11[0]11101 → C:1[1]1111`
  where a short left word stands for a long one.

What a proof of H4's hypothesis needs, as far as this lane got: a symbolic run-length version
of the phase map (blocks of 0s and 1s with lengths exact to some bound and then modulo a
small period) whose graph is finite and has no cycle through a sweep, plus phase I (`R`
non-empty, before the first right visit), not looked at closely yet. Either is a hand
argument to formalize, not an automaton the kernel can check in a batch. [open]

### 6. H1: the bounce and what it eats [ran] [hand]

A: 0 halts, 1 → 0LB. B: 0 → 1LC, 1 → 1LB. C: 0 → 1RD, 1 → 0RA. D: 0 → 1LB, 1 → 0RC.

- Exhaustive over every start up to 14 cells (`h1all.c`): at most 14 left visits (worst
  `A:[1]010000100001`) and 4 right visits. The left visits come in pairs 9 steps apart: `A`
  on the left end's `1` leaves `B` to write two cells beyond it, `[1]0 1101111 …` becomes
  `[1]1111 01111 …`, one cell longer each time.
- What a pair eats (`h1suf.py`, the tape at each left visit split into the part that
  differs from the start and the untouched rest): on `A:[1]0(10000)^k1` the untouched part
  shrinks by 2, 2, then 1, 4, 1, 4, … cells a pair, and the processed part is
  `10 1101111 (00 1101111)* (00 1111)?` (period 9, `110111100`); a run of 0s of length 4 in
  the junk costs about 4 left visits. On other junk the processed part has other periods (5,
  `11110`, on `0011 1011 …`), and avoiding `000` does not help: `A:[1]01001101100111`
  still makes 14.
- So H1 needs a measure of untouched junk that never rises, with the bounce paid by a lower
  level that resets when junk is eaten: a rank of the lexicographic kind the rank search
  builds, but over side automata that know where the processed part ends. `--refine` by the
  processed language (`A:[1]0(110111100)*`, `A:[1]0(1101111|00)*`,
  `A:[1]0(110111100)*1101111.*`; 7 to 12 s each) stops with 40 to 55 transitions left, and
  the stretch automata of §5 with 50. A weighted level that sees a 9-cell period and the
  boundary would need dimension near 10, past what the SAT search reaches. [open]

The probe sources are in `../docket4x2/rounds/` (H4: `touched.py`, `delta.py`, `dtrace.py`,
`dphase2.py`, `macro.py`, `adv.py`, `rvnolv.c`, `allB.c`, `allL.c`, `leftfirst.c`,
`nerode.c`, `sufdet.c`, `dcheck.c`; H1: `h1.py`, `h1ev.py`, `h1suf.py`, `h1all.c`).
