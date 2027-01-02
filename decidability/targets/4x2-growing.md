# (4, 2): the growing tier of the narrow survey (2026-12-29)

The growing lane. Targets from the narrow survey's growing tier (`4x2-narrow.md`,
`../data/4x2-narrow-exempt.tsv`, #22-#42): `hE` holes whose frontier visits grow with the word.
The model is the easy lane's #6 (`4x2-easy.md` §3-4): a step from one sweep to the next read in
closed form, checked against simulation, and side automata that parse what that step reads,
which let `utmost rank --sweep` find an ordinary rank with nothing exempt.

Order: #37 `---0LB_1RB0RC_1LD1RC_0LB0LA`, #27 `0LB---_1LC1RD_1LA0RD_1RB0RC`,
#29 `---0LB_1RC0LD_0RB1RB_1LB0LA`, #22 `1LA0LB_0LC---_1LA0RD_0RD1RC`,
#25 `---0LB_0LC1LB_1LA0RD_1RD1RC`, #30 `0LA0LB_1RB0RC_0RD---_1LA0RB`,
#23 `---0LB_1LC1RD_1RD1LD_1LA0RB`, #34 `---1LB_1LC1RD_1RD0LD_1LA0RB`.

Output: modules under `lean/Decidability/M4N2/Narrow/`, root `lean/Narrow2Batch.lean`, rows in
`../data/4x2-narrow2-proved.tsv`.

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing Collatz-like. #37's base-3 rounds terminate by a monotone digit argument (§1);
#27 and #29 grow blocks but read no residue map that expands and contracts.

## Log

### 1. #37 `---0LB_1RB0RC_1LD1RC_0LB0LA`: a stack of 1-runs, and base 3 at the bottom [hand, ran]

`A`: 0 halts, 1 → 0LB. `B`: 0 → 1RB, 1 → 0RC. `C`: 0 → 1LD, 1 → 1RC. `D`: 0 → 0LB,
1 → 0LA. Closed set: evtc's `B:.*[0]` (B at the right end writes 1s for ever). A visit is
`C:w[0]`, C on the blank right of the word `w`.

**Pieces.** C walks right over 1s. At a 0 it writes 1 and D reads the cell to its left:
- a *hole* `D` on a 0 moves left through 1s, `X 1 [D0] R -> X [D0] 1 R` (3 steps: D0 0LB,
  B1 0RC, C0 1LD), and at a 0 merges with it: `X 0 [D0] 1 R -> X 1 1 0 [C R]` (B fills the two
  0s, turns the 1 into 0, C goes on right);
- `1 1 1 [C0] -> [D0] 1 0 1` (D1, A1, B1, C0 1LD: a hole three cells back);
- `0 1 1 [C0] -> 1 1 1 0 [C ...]` (D1, A1, then B fills three 0s and turns C's 1 into 0);
- `0 1 [C0]` halts (D1 0LA, A0).
B never meets a 0 of the original word, so the closed cycler is never reached from a visit.

**A 1-run read in base 3.** Let C reach a 0 at the end of a 1-run of length `b` (the cells
between the previous 0 and this one). One round (`b ≥ 3`) cuts the last three 1s into a hole,
which walks left through the run and merges with the 0 in front of it:
`x 0 1^b [C0] y -> x 1 1 0 1^(b-3) [C0] 1 y`. After `r` rounds, `x 1^(2r) 0 1^c [C0] 1^r y`
with `c = b - 3r ∈ {0, 1, 2}`: `c = 1` halts, `c = 2` gives `x 1^(2r+3) 0 [C 1^r y]` (C walks
on), and `c = 0` is a hole that walks left through `1^(2r)` and the run before, and merges with
the 0 in front of that.

**The visit map in closed form [ran].** Write the word as 1-runs separated by single 0s,
`(…, c, a, b)` (a run may be empty: two 0s in a row; the blank on the left is empty runs):

- `b ≡ 1 (mod 3)`: halt;
- `b = 3k + 2`: `(…, a, b) -> (…, a + 2k + 3, k)`;
- `b ≡ 0`: `(…, c, a, b) -> (…, c + 2, a + b)`.

It matches the simulator on all 32,766 words of 1 to 14 cells (`../docket4x2/growing/v37.py`).
So the visits are a stack with its top on the right: `b ≡ 2` divides the top by 3 and pays the
next run, `b ≡ 0` pops. With three or more runs, `(runs, top)` falls lexicographically. With
two runs `(a, b)` the pop is `(a, b) -> (2, a + b)` (the blank pays the 2) and the count stays.

**Two runs: base 3 [hand, ran].** From a pop state `(2, m)` the `b ≡ 2` steps strip the trailing
base-3 2s of `m`, `j` of them; the digit after them halts the machine if it is 1, and if it is 0
the next pop is `(2, m + j + 2)` (the word grows a cell a visit and two at a pop). So two runs
are the map `m -> m + j(m) + 2` until the digit at `j(m)` is 1. It stops: with
`m = Q·3^(j+1) + (3^j - 1)` (digit `j` 0), `m + j + 2 = Q·3^(j+1) + 3^j + (j + 1)`, a 1 at
place `j ≥ 1` with the number `j + 1 < 3^j` below it. From then on only that low part `u`
changes, `u -> u + j(u) + 2`, which stays below `3^J` (adding 1 to `u`'s trailing 2s carries
into a 0, and `j + 1 < 3^j`) and rises, and `u = 3^J - 1` halts (the trailing 2s reach the
1). So `3^J - u` falls; `j = 0` takes one extra pop first. The low part is the same problem at
the scale `log m`, which is why visits grow so slowly: from `(0, m)` at most 16 visits for
`m < 200,000` (`../docket4x2/growing/two37.py`).

**A rank, with only the two-run visits exempt [ran].** No run-parse pair ranks with nothing
exempt (mod-3 1-runs on both sides leave 169 to 273 class transitions), as expected: the
two-run regime needs base-3 digits of a unary run, which no weighted automaton reads. With
`--exempt 'C:1*01*[0]'` (C at the end of a word of at most two runs) and
`--L 0=1.1,1=3.3 --R 0=1.1,1=3.3` (1-runs 1, 2, 3, then mod 3; 0-runs one class), the sweep
finds a rank: 62 levels. Default sides with the same exemption leave 22; `--L 0=2.1,1=3.3`
leaves 365. So `hE` is now the two-run map above, on tapes `1^a 0 1^b`.

### 2. #37 closed in Lean [lean]

`lean/Decidability/M4N2/Narrow/N37.lean` (root `lean/Narrow2Batch.lean`, row in
`../data/4x2-narrow2-proved.tsv`), about 600 lines, of which the emitted certificate is 60.

- **The certificate.** A smaller pair than §1's ranks too: `--L 0=1.1,1=0.3 --R 0=1.1,1=0.3`
  (1-runs mod 3 only, 0-runs one class) with `--exempt 'C:1*01*[0]'`, 21 levels, 16 KB of
  Lean, 13 × 6 side states. `--L 0=1.1,1=1.3` on both sides gives 32 levels and
  `--L 0=1.1,1=0.3 --R 0=1.1,1=3.3` 31; `1=2.3` on both and `L 1=3.3, R 1=0.3` don't rank.
  The emitted block reproduces byte for byte from the command in the module's header.
- **The machine part.** `hole_run` (a hole through `k` ones, induction), `hole_merge`, `round`
  (5 steps by `rfl`, `hole_run`, `hole_merge`, `C`'s sweep), `rounds` (induction on `r`),
  three terminal runs by `rfl` (`end1` halts in 3, `end2` 7 steps, `end0` a hole), and the
  two-run visit map `visit1`, `visit2`, `visit0`.
- **The arithmetic.** `strip` (induction on `j`: `b + 1 = 3^j (Q + 1)` gives a halt for
  `Q ≡ 1` and the pop to `(2, a + b + j)` for `Q ≡ 0`), `decomp` (every `m + 1` is
  `3^j (Q + 1)` with `Q`'s last digit not 2), `phase` (strong induction on `d = 3^J - 1 - u`),
  `entry`, `S_pop`, `S_all`.
- **The exempt classes.** Left classes `{0, 1, 2, 3, 5, 6, 9, 11}` are `1^a 0 1^b`, shown
  with three state sets (only blanks, `0* 1*`, `0* 1* 0 1*`, read from the far end) whose
  transitions are checked by `decide +kernel` (`dLz`, `dL1`, `dL2`, `classL_spec`).
- `decided` on `[propext, Quot.sound]`, `code_eq : machine.code = 68801109` by
  `decide +kernel`. `lockf -k .git/heavy-build.lock lake build Narrow2Batch`: 17 jobs (the
  rest cached), the module 6.1 s, 2.0 GB peak resident.

Two snags worth knowing. `decide +kernel` failed to synthesize `Decidable` for a conjunction
of three implications over `Fin 13 × Fin 2` that it proves one at a time (`dLz`, `dL1`,
`dL2` are split for that). And `omega` inside a proof whose context held the `strip`
implications and the strong-induction hypothesis pulled in `Classical.choice`; the same
arithmetic as separate lemmas (`mod3_zero`, `fit`, `entry_arith`, `not_two`, `div3_lt`, ...)
is on `[propext, Quot.sound]`. Bisecting by `#print axioms` on truncated copies found it.

### 3. Run-parse grid over the other seven [ran]

`../data/4x2-growing-grid.tsv`: the 16 pairs of four specs a side (1-runs mod 3, 0-runs mod 3,
0-runs mod 2, 1-runs mod 2, each with exact small lengths), evtc's closed set, nothing exempt,
15 s a try, 112 tries, 917 CPU-s. No rank. The fewest transitions left: #34 9 (eight
configs), #22 11, #29 11, #27 31, #25 26, #30 31, #23 59. #6's pair (`--L 0=3.2,1=0.1
--R 0=1.1,1=3.2`) at 60 s leaves 41 on #22, its near-sibling.

On #34 the 9 left (`UTMOST_RANK_DUMP`) are a loop through `B:10[0]11`, `C:1[1]11`,
`D:1[1]01`; runs from there enter the closed right-end cycler (`B:.*0[0]` etc.) after a few
hundred steps, so nothing is missing from the closed set. Exempting `B:[0].*` alone or
`D:.*[0]` alone with that pair leaves 8; on #23 62.

### 4. #27 `0LB---_1LC1RD_1LA0RD_1RB0RC`: block building [decided in §25]

`A`: 0 → 0LB, 1 halts. `B`: 0 → 1LC, 1 → 1RD. `C`: 0 → 1LA, 1 → 0RD. `D`: 0 → 1RB,
1 → 0RC. Frontier `C:.*0[0]`. From the frontier `C`, `A`, `B` walk left over the 0-run next to
the head writing `1 0 1` with period 3, so the state at the first 1 is fixed by the run's
length `z` mod 3. Visit steps, words as runs from the head (`../docket4x2/growing/rl2.py`):

- `z ≡ 0`: `A` meets the 1 and halts.
- `z ≡ 1`: the 1-run `b` behind grows and the zeros become blocks, the rest unread:
  `[0^1, 1^b, R] -> [0^2, 1^(b+2), R]`, `[0^4, 1^b, R] -> [0^1, 1^(b+4), R]`,
  `[0^7, 1^b, R] -> [0^2, 1^2, 0^2, 1^(b+4), R]`, and from there one `1^4 0^2` block per 6
  more zeros (`z = 10, 13, 16, 19` checked).
- `z ≡ 2`: `C` erases the first 1 and the walk right merges `1^b 0^c` into a 0-run; `c = 1`
  and `c = 4` halt, `c = 3` closes, `c = 2` gives `[…, 0^4, 1^(d+4)]` for `b = 2`, with
  `b = 1` halting and `b = 3` closing for `z ≥ 5`.

So a visit either reads one run pair or turns a 0-run into `1^4 0^2` blocks, which later visits
read as `z = 2` and `z = 1`. Mod-3 run classes on both symbols leave 51 to 130 transitions
(five pairs, 60 s). A closed form over block words is the next step; not reached.

### 5. #29 `---0LB_1RC0LD_0RB1RB_1LB0LA`: a family that counts by threes [read, ran]

`A`: 0 halts, 1 → 0LB. `B`: 0 → 1RC, 1 → 0LD. `C`: passes a cell (0RB, 1RB). `D`:
0 → 1LB, 1 → 0LA. Frontier `B:[0].*`. Going right, `B` reads every other cell and fills 0s;
at a 1 the head turns and `D`/`B` walk back, filling odd cells and clearing even ones. On the
family `(10)^a 1^b` (`../docket4x2/growing/vmap.py`, `CLOSED=BR,CR`):

- `a ≡ 0 (mod 3)`: `(10)^a 1^b -> 0^(2a+3) 1^(b-2)` (`b ≥ 3`), and
  `0^z 1^c -> (10)^((z+3)/2) 1^(c-1)` (`c ≥ 2`), so `a` climbs 0, 3, 6, … while `b` falls by 3
  every two visits;
- `a ≡ 1`: halts for `b ≥ 2`; `a ≡ 2`: `(10)^a 1^b -> 1 0^(4a-1) 1^(b-2)` for `a = 2, 5`.

General words are messier (229 segment families). With #6's pair the 7 transitions left
(`UTMOST_RANK_DUMP`) all land on the frontier `B:[0]…` or on `C:1[0]1`; exempting `B:[0]0.*`,
`B:[0]1.*` or `B:[0]00.*` leaves 5. A counter of 1-runs mod 3 times the run classes
(`../docket4x2/growing/runsides2.py --cR 3`) leaves 19 to 240. Not reached.

### 6. #22 `1LA0LB_0LC---_1LA0RD_0RD1RC` [read]

`A` sweeps left filling 0s; at a 1, `B` halts on a 1 and `C` either goes on left (`C0 1LA`,
so `1 0 0` read nearest first becomes `0 0 1`) or turns (`C1 0RD`). Going right, `D` passes 0s
and at a 1 `C` either turns left (`C0 1LA`) or erases and goes on (`C1 0RD`). Visits
`C:.*01[0]` grow by eating `0001` blocks; the long runs end in the left cycler `A:[0].*`.
Not read further.

`UTMOST_RANK_DUMP` with `--L 0=1.1,1=3.3 --R 0=3.3,1=1.1`: the 11 left are `D` on a 1 behind
`10` or `100` (`D1 1RC`) and `B:1[0]01`, interior steps of the walk right, not frontier visits.

### 7. #25 `---0LB_0LC1LB_1LA0RD_1RD1RC`: a carry that reads deep [read, ran]

`A`: 0 halts, 1 → 0LB. `B`: 0 → 0LC, 1 → 1LB. `C`: 0 → 1LA, 1 → 0RD. `D`: 0 → 1RD,
1 → 1RC. Closed set `D:.*[0]`. Visits `C:.*1[0]`, words as runs from the head:

- `[1, 0, 1^c, X] -> [1^3, 0, 1^(c-1), X]` (7 steps; `c = 1` merges the zeros);
- `[1^(2k+1), 0, 1^c, X] -> [1^2, (0 1)^(k-1), 0, 1^2, 0, 1^(c-1), X]` for `k ≥ 1`;
- `[1^b, …]` with `b ≥ 4` even closes.
- `[1^2, …]` is the carry: it walks the whole `(0 1)` block and rewrites it, e.g.
  `[2,0,1,0,1,0,1,0,1,0,2] -> [1,0,3,0,2,0,1,0,2]` in 61 steps; with a short tail it halts.

Visit chains over all words of up to 13 cells end in at most 7 visits (`[11, 0, 1]` the
longest). Token sides (`../docket4x2/growing/tokside.py`, tokens.py's automata, 2 1 1 / 3 1 1
a side) leave 59 and 142. Not reached: the carry needs its own closed form.

### 8. #30 `0LA0LB_1RB0RC_0RD---_1LA0RB`: blocks of 0^3 1^k [read]

Closed `A:[0].*`, `B:.*[0]`; visits `C:.*0[0]` and `B:[0].*`. Visit chains reach 9 over
12-cell words, odd counts dominating; the longest, from `[0^2, 1, 0^5, 1]`, builds
`[0, 1^4, 0^2, 1^6, 0^2, 1, 0^3, 1^4, 0^2, 1^4]`-style block words before closing: visits
alternate a 10-step one (`[0, 1, 0^3, 1^k, …] -> [0, 1^4, 0^2, 1^k, …]`) with a long one that
merges or splits the next block. Token sides leave 88 and 204. Not reached.

### 9. #34 `---1LB_1LC1RD_1RD0LD_1LA0RB` and #23 `---0LB_1LC1RD_1RD1LD_1LA0RB` [read, ran]

`A`: 0 halts, 1 → `1LB` (#23: `0LB`). `B`: 0 → 1LC, 1 → 1RD. `C`: 0 → 1RD, 1 → `0LD` (#23:
`1LD`). `D`: 0 → 1LA, 1 → 0RB. Going right, `B`/`D` turn `1^k` into `(1 0)^(k/2)`; going left,
`D A B C` turn `(1 0)^2` into `0 1 1 1`, so a pass trades the two textures. Closed for #34: the
right-end cycler `B:.*0[0]`, `C:.*[0]1`, `D:.*1[1]`, which writes `1` every 3 steps. #34 is the
closest of the eight to a rank: 9 transitions left under every run-parse pair tried (eight
grid configs and six more), a loop through `B:10[0]11`, `C:1[1]11`, `D:1[1]01` whose runs all
fall into that cycler within a few hundred steps. One-frontier exemptions (`B:[0].*` alone,
`D:.*[0]` alone) leave 8. Token sides leave 16 to 104. #23 sits 59 to 97 away, with a 14-pattern
evtc closed set. Not reached; #34's 9 look like a transient the levels can't weigh, not a
missing cycler, so a hand `hE` over both frontiers is the likely route, a lane's worth.

### 10. Visit-chain lengths [ran]

`../docket4x2/growing/chainlen.py`: visits before halting or closing, over every word of up to
12 free cells (13 for #25) with the frontier's suffix.

| machine | visits seen | ends |
|---|---|---|
| #22 (`C`, suffix `01`) | ≤ 5 | 3378 H, 687 C, 30 no visit |
| #25 (`C`, suffix `1`) | ≤ 7 | 3807 H, 289 C |
| #30 (`C`, suffix `0`) | ≤ 9 | 441 H, 3654 C |

They grow slowly with the word, as the tier's name says; none is bounded, so none closes by a
fixed number of exempt visits.

### Where the lane stands

Closed: #37 (Narrow2Batch). Read, not closed: #27, #29, #22, #25, #30, #34, #23, each with a
first closed form of its visit step and the run-parse, run-count and token sides tried. Nothing
Collatz-like.

### 11. The free machines of the tier: a mod-3 run-side grid [ran]

#24, #26, #28, #31, #33, #36, #38–#40, #42 (`4x2-narrow-exempt.tsv` ranks), four pairs each,
evtc's closed set, nothing exempt, 15 s a try, two at a time, about 10 CPU-minutes: no rank.
Transitions left (T: the limit passed first); a = `--L 0=1.1,1=3.3 --R 0=3.3,1=1.1`,
b = `--L 0=3.3,1=1.1 --R 0=1.1,1=3.3`, c = `0=1.1,1=0.3` both sides (#37's), d =
`0=1.1,1=3.3` both sides.

| machine | a | b | c | d |
|---|---|---|---|---|
| #24 `1LB---_0RC0LD_1RB0LA_0LC0RC` | 107 | 49 | 29 | 41 |
| #26 `0LA0LB_1LA0RC_1RD---_1RB0RD` | T | T | T | T |
| #28 `---1LB_1LC1RD_1RA0LD_1LA0RB` | 15 | 22 | 17 | 22 |
| #31 `0LA0RB_1RA0LC_1LD---_1LB0LD` | 100 | 68 | 36 | 48 |
| #33 `---1LB_1LA1LC_1RD0LC_0RC0LA` | 136 | 67 | 59 | 171 |
| #36 `---0LB_1RC1LD_1LA0RD_1RC1RA` | 196 | 57 | 69 | 121 |
| #38 `---1LB_1RC0LD_0RB0LD_1LA0LB` | T | T | T | T |
| #39 `1LB---_0LC0LB_0RD1RA_1RC1RD` | 109 | 29 | 33 | 76 |
| #40 `1LB---_0LC1LC_1RD0LA_0RC0RD` | 52 | 23 | 26 | 35 |
| #42 `0LB---_0RC0LD_1RB0LA_1LB0LC` | 56 | 16 | 18 | 24 |

#28 is #34's sibling (`C0 1RA` for `1RD`) and, like it, the nearest (15). No hand reading of
these ten.

## growing2 lane (2026-12-29)

Targets: #34 `---1LB_1LC1RD_1RD0LD_1LA0RB`, its siblings #28 `---1LB_1LC1RD_1RA0LD_1LA0RB` and
#23 `---0LB_1LC1RD_1RD1LD_1LA0RB`, and #29 `---0LB_1RC0LD_0RB1RB_1LB0LA`. The scripts named
below are in `../docket4x2/growing/g2/` (run from that directory; `tm.py` is the shared
simulator with `Pat` patterns, `c34.txt`/`s34.txt` are #34's evtc set and run sides).

### 12. #34: the two modes [hand, ran]

Reading the table as macros (checked against the simulator step by step):

- **Rightward**, states `B'` (left neighbour always 0) and `D'` (left neighbour always 1):
  `B'` on 1 → `D'`; `D'` on 1 writes 0 → `B'`; `B'` on 0 flips the 0 behind it to 1 and goes
  on as `B'` (3 steps, `0[0] → 10`); `D'` on 0 writes 1 and turns: `A` keeps the 1 behind, `B`
  two cells back moves left. So a right pass reads tokens `11` and `0` and stops at the first
  odd 1-run; its output has no `00` (`11 → 10`, `0` lengthens the last 1-run by one).
  `B'` at the right end is the cycler (closed); `D'` at the right end is the frontier `D`.
- **Leftward**, states `B C D A` reading `0 1 0 1` (right to left) and writing `1 0 1 1`, so
  `1010 → 1101` in tape order. `A` on 0 halts. Every turn right (`B` on 1, `C` on 0, `D` on 1,
  and `B`, `C` at the left end) leaves `1 0` and `B'` two cells on, which then reads a 1.
- Left-end visits `B:[0]w` take the form `B:[0] 1^2 0 (1^6 0)^k X` after the first one or two,
  with the prefix inert: the right pass crosses it as tokens and a zigzag of left turns 7 cells
  apart restores it. The visit map on `X` (`vmap.py`): `1^3 0 1^a Y → 1^(a+6) Y`,
  `1^9 0 … → halt`, `1^15 0 1^3 → (k+1) 1^3 0 1^3 0 1^6`, `1^3 0^2 1 → (k+1) 1`, even 1-runs
  at the end close, odd ones go to the right frontier.
- Across consecutive exempt visits the number of `00` in the word never rose (7,883 pairs over
  every word to 11 cells), and it fell in a third of them. Zeros, length, odd runs all rise.

### 13. #34: the visit map is a run transducer [ran]

Write a left-end visit `B:[0]w` as its runs of 1s, separated by single 0s (an empty run is
`00`). Over words of the form `[2, 6^k, …]` (every visit after the first one or two), checked by
simulation on families (`rules2.py`):

- The right pass from the left end crosses the even runs and stops at the first odd run `m`;
  everything after `m`'s partner `a` (the next run) is untouched by the visit.
- The way back is a zigzag that turns each even run `e` before `m`, right to left, into an
  image, with a phase `P0`/`P1` that every run `e ≡ 0 (mod 4)` flips:
  `I(2) = 1^3` (merges with what follows), `I(4i+2) = 1^6 0 (1^3 0)^(i-1)`; in `P0` a run
  `≡ 0` gets `I(e - 2)`, in `P1` it gets `I(e + 2)`; runs `≡ 2` look the same in both.
  The active run: `m ≡ 3` starts in `P0`, `m ≡ 1` (≥ 5) in `P1` as if it were `m - 2`;
  `I(3)·a = 1^(a+6)`, `I(4j+3)·a = 1^6 0 (1^3 0)^(j-1) 1^(a+3)`.
- Reaching the left end in `P1` halts; in `P0` the prefix `[2, 6^k]` comes back unchanged and
  the next visit is `[2, 6^k] ++ images ++ [a'] ++ rest`.
- So `[2, 6^k, 3, a] → [2, 6^k, a+6]`, `[…, 7, a] → [6, a+3]`, `[…, 11, a] → [6, 3, a+3]`;
  three 3s in a row halt within two visits (`[3, 3] → [9]`, `9 ≡ 1` with nothing flipping).
- Empty runs (`00`) in the zone are messier (`[0, 0, 3, 1, 2, 3] → [6, 5, 3]` touches the rest);
  the number of `00` never rose across a visit in any run tried.
- A linear measure in run classes (by position before / at / after the first odd run, and
  first / last run) separates every visit pair sampled (LP, `lpmu.py`, 1,618 pairs to 22
  cells); without the position classes no nonnegative one does.
- With the runsides pair `--L 0=1.1,1=3.3 --R 0=3.3,1=1.1` the exemption narrows to
  `D:(1|01)*10101[0]` and `B:[0]110.*` (or `B:[0]11011.*`) and still ranks (13–14 levels);
  plain `B:[0].*` with that pair leaves 13.

### 14. #34: what a proof needs, and what didn't work [ran, open]

- **The clean map is exact.** `pred.py` implements §13 for a zone with no empty
  run and `m ≥ 3`, and it matches the simulator on all 640 such words `110 x`, `|x| ≤ 12`.
  The other two kinds are not yet in closed form. For `m = 1` with partner `a`: `a = 0` or
  `a ≡ 0 (mod 4)` halts; `a ≡ 1` closes unless the next run makes a right-frontier case
  (`[2 | 1, 1 | 3] → [2, 3, 6]`); `a ≡ 3` closes or halts; `a = 4j + 2` gives
  `3, 3^j` and adds 3 to the next run (`[2 | 1, 2 | r] → [2, 3, r + 3]`), so with `m = 1` the
  rest is touched. Zone `00`s act roughly like a short run but shift work into the rest
  (`[2, 0 | 3, 3 | 2] → [2, 3, 3, 5]`).
- **First coordinate of a lexicographic potential: the `00` count.** Over every word `110 x`,
  `|x| ≤ 13`, with an odd run: when the zone holds a `00`, the count of `00` fell at that
  visit (1,995 of 1,995 that went on to a visit); when it holds none, it never rose (676 fell,
  575 stayed). The visits that keep the count are the clean and `m = 1` ones.
- **The second coordinate is still missing.** Each clean visit adds exactly 2 cells (flips
  pair off as -2/+2, and the active run adds 2). In long runs the inert prefix `[2, 6^k]` gains
  a 6 every one or two visits while the rest is used up, e.g.
  `[2,0,1,0,0,0,0,2,0,1,0,2,2,1,3,3,3,1,2] → [2,6,0,0,2,…] → [2,6,6,3,5,1,…] → … →
  [2,6^5,9,6,1,2] → halt` (`seq34.py`). So the measure is something like "what is left after
  the prefix", but neither its length nor its run count nor the length of `R` falls at every
  visit. A linear form over run classes needs position classes (§13).
- **Dead ends** (all on #34, each try under 100 s):
  - `--closed-start` with the learnt sets of `B:10[0]11` or `C:1[1]11` (16 and 26 left);
    `D:1[1]01` and the other loop configs have no closed set.
  - Run sides mod 6 (9 pairs; 9, 16, 19 left). Bigger level shapes (`--shapes
    2:1,2:2,3:2,4:2,5:1,6:1` leaves 13; `2:3,3:3,4:3` leaves 176). `--refine` with five
    run-structure patterns on `A` (17-23 left).
  - Narrowing `D:.*10101[0]` to right-pass output words (`D:(1|10)*10101[0]` and three
    others) with `B:[0]110.*`: 15 left each.
  - A stepwise potential summed over local windows (radius 2 to 5, nonnegative, falling at
    exempt steps; `steplp.py`): infeasible at every radius.
- **#28 behaves like #34.** The tables differ only at `C` on 0 (`1RD` vs `1RA`), one of the
  leftward mode's right turns, and on 3,000 random configurations the two machines had the same
  outcome and, when halting, the same halting configuration (`cmp28.py`). A proof of one should
  carry over.
- **Plan for a Lean proof of #34 (not started).** It would need these pieces:
  - Lemmas for one run, in each mode: the right pass over a token, the leftward zigzag over a
    run of each class mod 4 in each phase, and the active-run images.
  - Induction over the zone list, giving the clean visit theorem.
  - The `m = 1` and `00` cases, in closed form first.
  - The lexicographic potential, ending in `hE` for `D:(1|01)*10101[0]` and `B:[0]110.*`
    over the 14-level rank of §13.
  
  This is several times N37's hand part, because here the state is a word of runs, not two
  counters. The missing second coordinate is what to settle before writing any of it.

### 15. #29, #23: read, not pursued [ran, open]

- **#29** `---0LB_1RC0LD_0RB1RB_1LB0LA` is a bouncer over the closed set `B:.*[0]`, `C:.*[0]`.
  - The right pass (`B`/`C` alternating) fills every other cell with 1 until `B` meets a 1.
  - The left pass (`D`/`B`, then `A` after a `D` on 1) swaps pairs, and `A` on 0 halts.
  - Left-end visits alternate between a `(10)^a` prefix and a `0^z` prefix
    (`10101010 000001001001 → 0^9 101010001001 → (10)^5 1001010001001`). The raw suffix is
    eaten from the left, and a common suffix survives each visit.
  - Over 3,000 random words to 20 cells the visit word grew by 1 or 2 cells in 97% of visits
    (`g29.py`), and the longest visit chain at 30 cells is 12.
  - With `B:[0]0.*` exempt the rank leaves 5 (narrow-exempt TSV). This is the B-series shape
    (bounce map plus a measure on the raw part), so `BouncersBatch`'s B1/B4/B5 are the
    templates to read first.
- **#23** `---0LB_1LC1RD_1RD1LD_1LA0RB` (59 left) and **#28** (15 left) have visit chains of
  at most 8 and 10 at 30 cells. #28 is #34's twin (§14).
- **Collatz watch:** none of the four shows a Collatz-like map. #34's and #28's visit map is a
  run transducer with a Z/2 phase (§13), and #29 is a plain bouncer.

## growing3 lane (2026-12-29): #34's second coordinate

Targets: #34 `---1LB_1LC1RD_1RD0LD_1LA0RB`, then its twin #28 `---1LB_1LC1RD_1RA0LD_1LA0RB`.
Scripts in `../docket4x2/growing/g3/`, run from that directory: `vis.py` (fast left-end visit
simulator, `nextvisit`, `chain`), `cand.py`/`cand2.py` (the measure below), `tr.py` (a tracer),
`dfront2.py` (runs from the `D` frontier).

### 16. The second coordinate: `2|Y| + c(first run of Y)` [ran]

Write a left-end visit `B:[0]w` with `w = [2, 6^k] ++ Y` in runs (the inert prefix is the 2 and
every 6 right after it; `Y` starts at the first run after them that is not a 6), and let `|Y|`
be its length in cells. Then

    mu2(w) = 2|Y| + c(y1),   c(1) = 14, c(2) = 9, c(3) = 5, c(anything else or Y empty) = 0,

with `y1` the first run of `Y`, falls at every left-end visit that keeps the count of `00`:
0 failures in 44,925 such pairs (every word `110x`, `|x| <= 16`, plus 20,000 random long ones,
whole chains) and 13,007 more from words with runs drawn from 0..15. With the count of `00` first
(never rose in 20,435 visits from random words of 13–63 cells, and every visit kept the `110`
start), `(c00, mu2)` falls lexicographically at every left-end visit seen.

Why it works, roughly. A visit adds 2 cells (3 when it writes past the right end), so `|Y|`
rises by 2 unless the prefix gains a 6 (−7 each). The prefix gains none only when `Y` starts
with a 3 (`[3, a] → [a + 6]`), a 1 (`m = 1`, which leaves a 3 in front) or a 2 (`I(2)` merges
into the next image); the credit `c` pays for those, and after a 3 the next front is always
7 or more (no credit), after a 1 it is a 3. In the other visits the prefix gains a 6 and `|Y|`
falls by 3 to 5, more than the credit of a 3 in front (5 against 2·3 = 6).
How much `mu2` can rise at a visit that loses a `00` is not bounded by anything seen
(15 per lost `00` at most in the sample), so the pair stays lexicographic.

### 17. One linear measure, and a narrower exemption [ran]

- **`V = 2|Y| + c(y1) + 16·c00` falls at every left-end visit** (0 failures in 67,023 visits,
  every `110x` with `|x| <= 15` plus 30,000 random words, whole chains). A visit that loses `00`s
  raised `mu2` by at most 15 per `00` lost (17 for five) in the sample, so `K = 16` is just
  enough there and the lexicographic pair isn't needed. A visit adds 2 to 6 cells (each extra one
  is a write past the right end).
- **Narrower exemptions rank once the right side sees 1-run parity.** With the sides
  `--L 0=2.1,1=3.6 --R 0=2.1,1=2.2` (and several other pairs with `1=2.2` on the right), a
  rank goes through with only the clean visits exempt:
  `B:[0]110((11)(11)*0)*111(11)*(|0.*)` (zone of even runs, single separators, first odd run
  at least 3) and `D:10110((10)*110)*(10)(10)*1[0]` (the right frontier reached that way),
  10–19 levels in under a second. So the rank crosses every visit with an empty run in its
  zone and every `m = 1` visit by itself. With the old pair `--R 0=3.3,1=1.1` the same
  narrowing leaves 15 to 47.
- That narrowing does not shrink `hE` as much as it looks: a clean visit can be followed by a
  non-clean one (the next zone reaches into the untouched rest, which can hold `00` or a 1-run),
  and the induction on `V` needs the next exempt visit explicitly, so the `00` and `m = 1` visits
  still have to be simulated by hand.

### 18. Only the left-end visits exempt; #28 from #34 in Lean; the way back as tokens [ran, lean, open]

- **A rank with only the left-end visits exempt.** With parity on both sides the `D` frontier
  needs no exemption: `--L 0=2.1,1=2.2 --R 0=2.1,1=2.2 --exempt 'B:[0]110.*'` ranks #34 in 12
  levels (0.1 s), and so do `B:[0].*` and five other side pairs (10–22 levels). #28 ranks the
  same way (13 levels). [ran]
- **#34 reduced in Lean** (`Decidability.M4N2.Narrow.N34`, target `Growing34`): the emitted
  closed set, exemption and rank of the line above, `machine_decided_of_exempt` and `code_eq`
  (258,410,376), axioms `[propext, Quot.sound]`. What is left is `hE`: every left-end visit
  `B:[0]110x` halts or reaches the closed set. [lean]
- **#28 is decided by any decider of #34** (`Decidability.M4N2.Narrow.N28.decided_of`,
  `code_eq` 258,395,637, axioms `[propext, Quot.sound]`). The tables differ only at `C` on 0.
  Only `B` on 0 (`1LC`) leads to `C`, and it leaves a 1 on the head's right, so after one step
  `C` on a 0 always has a 1 on its right, and there #28's `1RA`, `A 1LB`, `B 1RD` reach in three
  steps the configuration #34's `1RD` reaches in one. The one configuration class outside that
  (`C` on 0 with 0 on its right) halts in #28 in two steps. So one `hE` closes both. The visit
  maps agreed on 5,000 random words before this was seen (an inline check). [lean]
- **The way back, token by token** (`lptok.py`, `lptab2.py`, `lptab3.py` in `g3/`). At the turn
  the cells from the left end are the right pass's tokens `1^j 0` (the visit's own `1 0` first,
  then `1^(e/2-1)` tokens of 1 and one of 2 for each even run `e`, `(m-1)/2` tokens of 1 for the
  odd run `m`). Going left, the head reaches each token's 0 in `B` or `D`. Write `R` for the runs
  right of that 0 (the way back's output so far, then the untouched rest). Over 8,000 random
  visits, with `x`, `y` the first runs of `R`:
  - `D`, `j = 1`: `[0, x, …] → [2, x, …]`, then `B` (5,723 of 5,723).
  - `B`, `j = 1`: `[x, …] → [0, x + 1, …]`, then `D` (7,788 of 7,788).
  - `D`, `j = 2`: `[0, x, …] → [0, x + 3, …]`, stays `D` (all 3,802).
  - `B`, `j = 2`, `x` even: `x = 4k + 2` gives `[2, 3^k, y + 3, …]` and stays `B`;
    `x = 4k` gives `[0, 3^k, y + 3, …]` and goes to `D`.
  - The first arrival after the turn is `B` with `R = [a + 2, …]`, `a` the run after `m`.
  
  In `D` the run on the right always starts with 0 and in `B` with 2 except at that first
  arrival, so `x` is something other than 2 only there, when `m = 1`. A clean visit uses only the
  first four rules (`B`, `j = 2`, `x = 2` included), and §13's images follow from them: tokens
  `1, 1` take `D` back to `D` and put a 3 in front, so a run `4i + 2` keeps the phase and a run
  `4i` flips it. Reaching the visit's own token in `D` gives the next visit `[2, …]` (which is
  why every visit word starts `110`); in `B` it halts.
- **What makes the rest hard.** Tokens with `j >= 3` (from `00` in the zone) and `B, j = 2` with
  odd `x` (`m = 1`, `a` odd) start excursions that are visits of their own on `R`: every move
  right is the right-pass mode (`B 1RD`, `C 1RD`, `D 0RB` all lead into it), so an excursion
  crosses `R`'s even runs, turns at its first odd one and comes back with excursions of its own.
  They change up to 9 runs of `R` (`lptab3.py`). So the visit map is a recursion, visits inside
  visits, not a finite transducer over a bounded window. A Lean
  `hE` needs a lemma for the right pass (easy: tokens `11 → 10`, `0` lengthens the last run),
  the four bounded token lemmas above, the `B, j = 2` family with induction on `k`, and then the
  nested excursions in closed form, with the induction on `V` (§17) outside. [open]
- **The stepwise route is closed off for now.** `lplevels.py` over the partial rank with
  nothing exempt (12 transitions left: `B` on 1 in the right pass and `C` on 0 at the turn)
  finds no level with features `ones`, `pairs`, `states`, `part` or `marks`. [ran]

### 19. #34 and #28 decided by two descents [lean, 2026-12-31]

The extra 1 of a long token in §18 is enough to express the whole
recursion. In `Narrow/N34Scan.lean`, let `S(w)` start in B on the
first letter of `w`, with `10` immediately to the left. The result is
`done` if we have settled, or the phase and the remaining right word on
return to that 0. Write `b(v)` for B with `11v` on the right, and `d(v)`
for D with `0111v` on the right. Crossing a token applies `pop`, sending
`b(v)` to `d(v)` and `d(v)` to `b(0111v)`. All operations propagate `done`.

    S(empty) = done             S(1)    = b(empty)
    S(10v)   = b(v)             S(11w)  = pop(S(w))
    S(0w)    = b(111v)          if S(w) = d(v)
             = pop(S(1v))       if S(w) = b(v)

`Scan.sound` proves the rules with the rest of the left tape arbitrary.
For the last rule the first three steps extend the token by one 1.
Returning in B to that extended token launches a scan on `111v` in
six steps, which accounts for the extra `pop`.

**Inner descent.** Write `z(w)` for the number of occurrences of `00`,
including overlaps. `scan_total` proves existence by induction on
`(z(w), |w|)` together with the following bound. A returned word `v` has
`z(v) ≤ z(w)`, and in case of equality its length is at most `|w|` in B
and `|w| − 2` in D. The key case is the nested call on `1v` in the last
rule. If `v` is empty or starts with 0 the call is immediate. Otherwise
either `w` starts with 0, so that one pair was lost, or `w` starts with
1 and returned `b(v)` with `v` starting with 1. Only a turn can do
that, hence `w = 10v`. The two saved cells pay for the `pop`.

**Outer descent.** From a visit on `110Y`, only `S(0Y) = b(v)` returns to
a visit, on `110 111v`. Inserting `1111110` at the front of `Y` preserves
the phase and inserts the same block in front of the new suffix
(`Scan.inert`). `N34Decided.lean` proves settling for all numbers of
such blocks at once by induction on `(z(0Y), 2|Y| + credit(Y))`. The
credits for initial runs 1, 2 and 3 followed by a zero are 14, 9 and 5,
respectively, and zero otherwise.

- A leading 0 loses a pair. With one 1 the nested call leaves a run of
  three and the suffix grows by at most four cells if the pair count stays.
- With two 1s the new suffix starts with six and can gain at most four
  cells. With three followed by a zero the turn gains two cells. Three
  alone give six alone, which settle.
- With at least four 1s, the first two pairs apply `pop` twice, so we
  can set aside another `1111110`. At equal pair count this saves at
  least three cells, and the remaining suffix starts with three 1s,
  so its credit is at most five.

The 12-level rank of §18 now gives `N34.decided`, and the detour
simulation gives `N28.decided`. Both deciders and both correctness
theorems use only `propext` and `Quot.sound`. Check with
`cd lean && lake build Narrow2Batch`. The two rows for the class build
are in `4x2-narrow2-proved.tsv`.

### 20. #23 decided by bounding a chain of nested calls [lean, 2026-12-31]

For `---0LB_1LC1RD_1RD1LD_1LA0RB`, the 12-level rank over the
14-pattern closed set from `evtc.py` leaves `D:.*10101[0]` and
`B:[0].*` exempt. The proof under
[`Narrow/N23/`](../../lean/Decidability/M4N2/Narrow/N23/) handles
both by working with an arbitrary unread word on the left.

**The four returns.** Start `F(w)` in B on the first cell of `w`
just right of a blank. Returns A, B, C and D are on the next unread
cell on the left in the indicated state. Their right words for a
payload `v` are respectively `11101v`, `01v`, `101v` and `1101v`.
Let T and U supply a 0 or a 1 as the next unread cell. Write
`R = TU`, `P(w) = F(1w)`, `E(w) = U²P(w)` and `H(w) = TE(w)`.
Here `[k]` denotes `1^k 01`, with `t, a, d, b` short for
`[2], [3], [4], [5]`. The rules in `Scan.lean` are reaches
between configurations, with `done` meaning halt or enter the closed set.

    F(empty) → done       F(1)   → C(empty)     F(10v) → C(v)
    F(11v)   → R F(v)     F(0v)  → U F(v)       H(empty) → done

    T A(v) → done         T B(v) → C(v)         T C(v) → E(v)   T D(v) → A(v)
    U A(v) → B(tv)        U B(v) → B(1v)        U C(v) → D(v)   U D(v) → H(v)

**Two ways to continue.** Write `G(w) = E(aw)`. Its live exit
is `B(ax)`. At the blank left end `C(aw)` therefore leads through
`G(w)` and `B(ax)` to `C(ax)`. Inside a scan, though, if `H(y)`
leads to `B(aw)` then `G(y)` leads to `G(11w)`. Thus we need to
bound a whole chain in which every output is prefixed by `11` before
the next call.

A `Trace z m w` in `Trace.lean` records a finite chain from `G(w)`.
The output `x` at index `i` (starting at 0) has fewer than `z`
adjacent pairs of zeros, or exactly `z` pairs and weight at most
`m − 2i`. Count overlaps and include a final explicit zero paired
with the first implicit blank. Two useful operations are proved on
these chains.

- If `H(y)` leads to `G(w)`, discard the first entry of the trace
  for `w` to get one for `y`, at budget `m − 2`. Two such operations
  take a trace for `111x` to one for `btx`.
- Transform a trace for `11x` into one for `bdx` by prefixing
  **each output** by `ad`. This costs just two units in the initial
  budget. In fact `H(dx)` leads to `G(11x)`, and when the latter
  returns `B(ay)`, `H(bdx)` leads to `C(ady)`. So `G(bdx)`
  returns `B(aady)`, with next argument `11ady = bdy`.

**The induction.** Parse blocks `[k]` followed by a final run of ones.
The table gives the first block's contribution to three costs. Later
blocks contribute their ordinary weight in all three. Four extra ones
add three to each column's entries once `k ≥ 4`, since crossing two
more pairs sends A or C back to itself with `t` prepended to the payload.

| First block | [0] | [1] | [2] | [3] | [4] | [5] | [6] | [7] |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Weight W | 4 | 6 | 3 | 0 | 2 | 4 | 6 | 3 |
| Induction cost M | 4 | 4 | 3 | 0 | 0 | 0 | 2 | 2 |
| Trace budget L | 8 | 5 | 7 | 4 | 1 | 3 | 5 | 2 |

The final run has weights `0,0,1,1` repeated with increments of three.
See `Weight.lean` for its other costs. A zero followed by a blank lets
us appeal to the induction hypothesis for fewer pairs.

Induct on the pair count `z` of `w`, then `M(w)`, then length with
a leading `[7]` given first place in ties (needed for the call from
`[9]`). The report for `H(w)` is either `done` or one of the following.
In both the output has at most `z` pairs and its weight bound is
required only at equality.

- `C(x)` with `x` starting with `a` or `b`, weight at most `W(w) − 1`
  and a trace for `11x` at budget `L(w) − 2`.
- `B(ay)` with `y` of weight at most `W(w) + 1` and a trace for
  `11y` at budget `W(w) − 1`.

Thus `G(w)` settles or yields an output of strictly smaller
`(z, W)`, and has a trace at budget `L(w)`. The first property
proves descent at the blank left end. For the other inputs,
`Returns.lean` classifies arbitrary scans using the reports, and
`Decided.lean` inducts on the remaining left word. The two exempt
families enter a scan or a return in at most three steps.

`lake build Narrow2Batch` checks the decider and correctness theorem
`N23.decided` at code 65312136, both using only `propext` and
`Quot.sound`.

### 21. #30 decided by a cost through the first even gap [lean, 2026-12-31]

`0LA0LB_1RB0RC_0RD---_1LA0RB` differs from #16 only on D reading
1. The proof in [`Narrow/N30/`](../../lean/Decidability/M4N2/Narrow/N30/)
uses the same [scan setup](4x2-few2.md#16-16-decided-by-counting-even-gaps-lean-2026-12-31).
A gap `k` means `0^k 1`. Omit trailing blanks and write `p` for 1
and `d` for 3. B on a 1 with gaps `w` to its right can return in A
on the preceding cell with a blank followed by `G(w)` on its right.
A halt or escape in any call settles the whole scan.

B now replaces `101` by three blanks and continues right in B.
On the way back the three blanks can trigger two further scans.

    G(empty)        = p
    G(0,w)          = done
    G(k+2,w)        = p,k,w
    G(p)            = done
    G(p,0,w)        = add3(G(w))
    G(p,2j+2,w)     = 4,p^j,G(w)
    G(p,2j+3,w)     = d,p,G(p^j,G(w))
    G(p,p,w)        = d,p,p^j,G(x)       if G(w) = 2j+1,x
                    = 2,p,G(p^j,G(x))    if G(w) = 2j,x

Here `add3` increases the first gap by three. Every live result
starts with a positive gap.

**Odd gaps.** On words of odd gaps, define `K` by
`G(p,w) = d,p,K(w)` on a live return. Induct on the sum of
`max(k−3,0)` over all gaps, then on the number of gaps. A live
`K` strictly decreases a positive sum. At sum zero only `p,d` occur.

    K(empty) = K(d) = done       K(p)     = p
    K(p,d,w) = d,p,K(w)          K(d,p,w) = p,p,p,K(w)
    K(d,d,w) = d,p,K(p,w)        K(p,p,w) = p,d,p,K(K(w))

The last rule needs a guarantee about the second call. Prove that
every live result `x` at sum zero is stable, meaning `K(p,x)` settles
and `K(x)` settles or yields `p^(3j+1)`. The base is `p`. Prepending
`d,p` or `p,p,p` preserves stability, and `p,d,p,p^(3j+1)` is stable.
The checks use that `K(p^n)` settles for `n = 2` and for `n ≥ 4`.

**At least one even gap.** Induct on the number of even gaps, then
a cost, then the number of gaps. Read the tape in pairs `00` and
`01` up to the first unmatched 1, which ends the first even gap.
Encode these pairs as 1 and 0 respectively. The cost is the number
of pairs plus two, with the two waived for words ending in `11`,
`000` or `0001`, and for the three exact words `01`, `00` and `001`.

A scan cannot increase the even count. When it preserves a positive
count it cannot increase the cost either. For example, in the last
rule a leading even gap in the result of `G(w)` puts the remaining
calls at lower count. If instead `w` starts with `p` and the count
is preserved with an odd leading gap, the result must be `d,p,y`
and the second gap of `w` is positive. Dropping `d` saves at least
two units of cost. The two initial units in `p,p,w` contribute two
more, enough for the final prefix `d,p,p`. If `w` starts with
`k+2`, the nested argument `k,...` saves three units except at
`k = 0,2`, where the call can be evaluated directly.

The shared [`GapScan/Frontiers.lean`](../../lean/Decidability/M4N2/GapScan/Frontiers.lean)
turns total scans into settlement on all tapes in A and B by induction
on the left word. C and D halt or reach A or B in at most two steps.
This needs only the blank half-tapes in the two escaping states as a
closed set. `lake build Narrow2Batch` checks `N30.decided` at code
479115919 and its decider, both with only `propext` and `Quot.sound`.

## 22. #26, a binary descent after stripping pairs [lean]

`0LA0LB_1LA0RC_1RD---_1RB0RD`, code 472056025. The proof is in
[`Narrow/N26/`](../../lean/Decidability/M4N2/Narrow/N26/).

Read the left half nearest first. Write P = 10 and R = 110. A scan
starts in A on the word w with an arbitrary right half. The first
return to that half gives a state b, c or d and the new word x.
A stop includes an escape into the left blanks. The rules are

- `11w → d Pw`. On `Pw` scan w, exchange b and d, and prefix P to
  the output. A c return stops.
- On `0w` scan w. A d or c return with x gives b or d respectively
  with `1x`. On b with x scan x again. A b or d return with y gives
  c or d respectively with `0y`. A c return stops.
- Empty and singleton 1 stop. Stops propagate.

Take the nearest bit as least significant with a final sentinel 1.
Every return strictly decreases this binary number. The rule with
two calls thus terminates too.

At B on the right blank, a d return with x restarts on Px. A b
return with x gives Rx and then `PP0x`. Here x starts with 1. If x
returns d the next b turn gives `PP0PP11…`, in the verified closed
set. The only other continuing case has two more scans on x and its
output, returning b and d in order. With z the final output, the new
word is `PPP0z` and z starts with P.

Consider `P^m 0t` with t starting in 1 for even m and P for odd m.
Induct on the binary value of t alone. For even m a d on t leads
to the glider. A b,d pair on t gives `P^(m+1) 0t₂`, with t₂ the
second output. For odd m a d on t has output Pu with u starting
in 1. Two visits give `P^(m+3) 0u`. Both changes decrease the value.

The exceptional case is odd m and b on t. Applying the restart
rule above forces **b,d,b,d,d** on t and successive outputs. The
last output is Pu with u starting in 1. The next word is
`PPP0 P^m R u`. To repeat this case the first two scans on
`P^m R u` force a b,d pair on u. The third and fourth leave
`P^(m+2) 0s` for s starting in 1. The fifth gives `P^(m+2) R v`.
We now have `PPP0 PPP R P^(m+1) R v`. The inner `P^(m+1) R v`
returns d since m+1 is even, forcing a second b where d was needed.
This proves the bound independently of the depth of the stacks.

All b restarts are now settled. On arbitrary `P^m w`, a d restart
only adds a P to the stack and decreases the value of w. Finally
induct on the unprocessed right half. B on 0 launches a scan with
a 1 waiting, and B, C and D on 1 all advance or halt.
`lake build Narrow2Batch` checks `N26.decider` and `N26.decided`
for all states and finite tapes with only `propext` and `Quot.sound`.

## 23. #65, gliders with an arbitrary number of blocks [lean]

The long-tier sibling of #26, `0LA0LB_1LA0RC_1RD---_1RB0RB`,
code 472056023, changes only D on 1. See
[`Narrow/N65/`](../../lean/Decidability/M4N2/Narrow/N65/).

Again take the left word nearest first. Write P = 10, R = 110,
S = 010 and T = 0100. A B block is any word starting with R or S.
Let A(w) be the result of a left scan. The possible returns have
the forms b v, c 0v and d Px, with v a B block. The scan on 11w
gives d Pw. To scan 0w or Pw apply J or JK respectively to A(w).

- K processes a waiting 1. It sends b v to c 0v, d Px to b Sx
  and c 0v to a stop.
- J processes a waiting 0. It sends c 0v to d Pv, d Px to b Rx
  and b v to K applied to A(v).

As in #26, the binary number with a sentinel 1 strictly decreases on
every return. Both nested calls terminate by the same induction.
At B on blank, b v restarts on Rv, d Px on Sx, and c halts.

**Nonhalting.** Any RR prefix returns to another RR prefix. For the
second family, if A(0x) = b v, the rules give

    A(0Tx) = b Tv,       A(SRx) = d PRv.

In particular, A(011w) = b Rw. A frontier word `SR T^k 11w`
therefore returns to `SR T^k 110w`. The decider recognizes both
families plus the left escape. `Glider.lean` proves that every
configuration accepted by this test runs forever.

**Prefix control.** Write G for a word Rv with v a B block, and
call v clean if A(v) cannot return c. `Prefix.lean` proves three
statements together by induction on the length of x in A(Sx).

- For arbitrary x, the possible non-stop returns are b G, b SG,
  c 0SG, d PG and d PSG.
- For x = G only c 0SG and d PG remain.
- For x = SG only b SG remains.

In the b SG returns and the second statement's d PG the block
inside the output G is clean. For clean v, A(SRv) stops or gives
d PG. This also settles b SG restarts, since the next two visits
give TSG and a return in B starting with R then feeds the RR glider.

**Descent.** At SRx the only case needing recursion is A(0x) = b v,
which replaces x by v. The displayed equations carry this step through
k leading copies of T. If A(0x) cannot return b, induction on k suffices.
Indeed A(Tx) cannot be b G, since that requires b on 0x. The other
prefix cases end the run, feed a glider, or reduce to k−1 blocks.

It remains to consider `SR T^k x` for every k by induction on the
length of x. A d return on x gives a glider, and c or stop precludes
b on 0x. A b return with Ry changes (k,x) to (k+1,y), cutting three
cells from x. A b return with Sy invokes A(Sy). Only d PG and d PSG
can cause another b on 0x, replacing x by SG or SSG. The last two
prefix statements settle those cases. This closes all SR words,
then all S words and all right-frontier visits. Induction on the
unprocessed right half gives the theorem on arbitrary finite tapes.

`lake build Narrow2Batch` checks `N65.decider` and `N65.decided`
with only `propext` and `Quot.sound`.

## 24. #31, a cost on alternating stretches [lean]

The fifth zigzag, `0LA0RB_1RA0LC_1LD---_1LB0LD`, is decided for all
states and finite tapes. See [`4x2-zigzag5.md`](4x2-zigzag5.md) §4
for the scan rules, cost and proof, and
[`Narrow/N31/`](../../lean/Decidability/M4N2/Narrow/N31/) for the Lean modules.

## 25. #27, odd runs and five restarts [lean]

`0LB---_1LC1RD_1LA0RD_1RB0RC` (code 837,678,883) is decided for
every state and finite tape by `Decidability.M4N2.Narrow.N27.decided`.
The proof is in [`Narrow/N27/`](../../lean/Decidability/M4N2/Narrow/N27/).
It replaces the frontier analysis in §4 by a leftward scan.

**Scan.** Read the left word nearest first, including the head. Let
F(w) be C on `00w` until it settles (halts or enters the blank
left walker in A, B or C) or crosses to the first cell to the right.
Write d(x) for a return in D with x on the left and c(x) for a
return in C with `0x` on the left. With a 1 waiting, a further
step gives the operation J, taking d(x) to c(x), c(x) to d(00x)
and stop to stop.

| w | F(w) |
|---|---|
| empty, 0, 00, 01, 001v | stop |
| 1v | d(111v) |
| 010v | J F(00v) |
| 011v | J² F(0v) |
| 000v with F(v) = stop | stop |
| 000v with F(v) = c(x) | d(1100x) |
| 000v with F(v) = d(x) | J F(x) |

In the last three rows, crossing the first three zeros writes
`101` on the right. A d(x) return over the first 1 sets up
the scan on `00x`, leaving one 1 waiting. In a d(x) return from v
the length of x is `|v|+2`, in a c(x) return it is `|v|+1`. Thus
all recursive calls are shorter. The rules are realized in
`Scan.sound` and totality is `scans`.

**Right frontier.** With the right half empty, c(x) restarts F on x.
A d(x) return takes four more steps to C on a fresh blank with
`00x` on the left. Counting the fresh blank, the restart input is
`0x`. Compare this restart with the previous input by counting
odd-length runs of either bit after discarding all leading zeros.
Both normalized results x have an even number of leading zeros.
Prepending 00 keeps the cost, and prepending 11 adds the parity
of the leading zeros. These facts give `Scan.cert` by induction.
The count never increases and the equal-cost rules are exactly

```
1v   → d(111v)
011v → c(00x)      if 0v → c(x)
000v → c(11x)      if  v → d(x)
000v → d(1100x)    if  v → c(x).
```

For example, in the nested rule, equality forces both calls to
preserve the count. The first is a d exit and hence x begins in 11.
So F(x) just prepends 11, and J changes d to c. Conversely
`Clean.realize` proves that every derivation here is an actual
scan at equal cost.

The rules force an odd number of leading zeros on inputs exiting
in C and an even number on inputs exiting in D. After C, the next
equal-cost exit must therefore be D. After D, the restart begins
`011`, forcing the second rule. Its restart begins `00` and has an
even number of leading zeros, forcing the fourth rule. That gives
`01100…`, then `0011…`, where the rules end. The upper bound
of five (C D C D C) is attained on nine zeros followed by a 1
(`sharp`). Six times the run count plus the remaining allowance
of equal-cost moves decreases strictly.

Induction on the unexamined right word now handles arbitrary starts.
In particular B on 0 launches C with a 1 waiting, so one further
step after a return consumes that cell. `lake build Narrow2Batch`
checks the executable and proof with only `propext` and `Quot.sound`.
On all 6,152 choices of state, head and words of lengths 1 to 7, the
decider agreed with direct simulation for 800 steps (2,693 halts,
longest halt 240 steps).

## 26. #54, a growing family behind repeated 10000 blocks [lean]

`0LB---_0LC1LA_1RD0LA_0RC0RD` (825,767,630) is decided by
`Decidability.M4N2.Narrow.N54.decided` in
[`Narrow/N54/`](../../lean/Decidability/M4N2/Narrow/N54/).
The right scans can be arbitrarily deep. The frontier calculation
below uses the same law behind any number of leading `10000` blocks.

**Scan.** Let D(w) denote the excursion on the right word w from
its first cell in D until it halts, escapes right, or crosses one
cell to the left. The first two outcomes are stop. Write a(x), b(x),
c(x) for exits in A with x, in B with 0x and in C with 00x. Define
E(w) to be 10x on a b(x) exit and 000x on a c(x) exit. Leave E
undefined on stop and a. The scan rules are

| Input | Result |
|---|---|
| empty or 0 | stop |
| 01w | b(0w) |
| 00w | b(E(w)) if E(w) exists, else stop |
| 1w with D(w) = stop | stop |
| 1w with D(w) = a(x) | b(x) |
| 1w with D(w) = b(x) | c(x) |
| 1w with D(w) = c(x) | a(E(00x)) if E(00x) exists, else stop |

The length of every return including its omitted zeros equals
the input length. In particular the last rule's call on 00x is
shorter. This gives totality by induction on length.

**Left frontier.** From A at a blank left end with w to its right,
three steps start D(00w) with a 1 waiting on the left. This either
settles or brings the head back to A at the blank left end with
`H(w) = 10 E(w)`. For `M = 10000`, `H(Mw) = M H(w)`, including
simultaneous undefinedness. We may therefore strip any number of
M blocks. A c(x) exit gives H(w) = Mx, shortening the remaining
word by two. A b(x) exit gives H(w) = 1010x, then H²(w) = M00x.

For inputs beginning 00 the same two-visit law gives
`H²(00w) = M00 E(w)` whenever the first visit continues. So we
only have to understand iterations of E. Each step gives 10x
or 000x. A word 10x goes to 000y if D(0x) = b(y), and otherwise
stops. On 000x, two steps give 00000y if D(0x) = b(y), and
otherwise the word stops. On 00000x, two steps give 0000010y
under that same condition. This is the marker. In particular

```
E²(000001v) = 00000100v
H⁴(M^k 00000001v) = M^(k+2) 0000000100v.
```

The latter law (`glide`) proves nonhalting on the marker for
every k and v. The decider recognizes these words in A at the blank
left end and the escape in D at a blank right end. Induction over
the unprocessed left word extends the frontier proof to all starts.

`lake build Narrow2Batch` checks the executable and proof with only
`propext` and `Quot.sound`. On all 6,152 choices of state, head and
words of lengths 1 to 7, the decider agreed with direct simulation
for 1,500 steps (2,211 halts, longest halt 30 steps).

## 27. #56, twelve contexts for two pass iterations [lean]

`---0LB_1RB0RC_0RA0LD_1LC1LD` (68,763,703) is decided by
`Decidability.M4N2.Narrow.N56.decided` in
[`Narrow/N56/`](../../lean/Decidability/M4N2/Narrow/N56/).
The counter observed in [`4x2-macro.md`](4x2-macro.md) under Collatz watch can take
many visits to reach the next block of input. The induction below
consumes the original word independently of the visit count.

**Pass.** Enter B on a right word w, with a 1 immediately before
it. A return in C or D on this 1 takes one more step to D, writing
0 or 1 respectively. Include that bit in the result f(w). Left
of the 1 the tape is untouched. The only defined cases are

```
f(0w)   = 1 f(w)
f(101w) = 011 f(w)
f(11w)  = 010 w.
```

Propagate undefinedness through all operations. An undefined pass
halts or enters B on the blank right end. At B on a blank left
end with w on the right, one step sets up this pass. On return
D takes three steps back to B there with `0 f(w)` on the right.
The following returns thus iterate `t(v) = 1 f(v)` after stripping
that first 0.

**Two iterations.** Write X(w), Y(w) for termination of iterating
f and t respectively. The three key implications are

```
Y(w) → Y(101w)       t(101w)  = 101 t(w)
Y(w) → X(011w)       f²(011w) = 011 t(w)
X(w) → Y(0w)         t²(0w)   = 1010 f(w).
```

Each follows by induction on the terminating iteration to the
left, using the first implication in the third. They replace
unbounded stacks of `101` and `011` blocks. For instance X(111w)
reduces in two steps to X(101 t(w)), hence it suffices to know
Y(f(t(w))).

Read a context from the inside out, with a bit denoting a prepend
and f denoting the pass. For instance `Yf1f` is Y(f(t(w))).
The following twelve contexts suffice for a joint strong induction
on the length of w (`Contexts.lean`, `Safe`).

```
X   Y   X1f   Yf   Yf1f   X11f   X10f
Yf1ff   Yff   Yf1f1f   Yf1fff   Yf1ff1f
```

Split the input into 0, 100, 101, 110 and 111 prefixes and the
shorter boundary cases. The pass rules and the three implications
give instances on shorter suffixes. Three other contexts from the
calculation disappear because f(1w) always starts with 0 when
defined, so `X11f1` and `X10f1` hold unconditionally.

Finally induct on the unprocessed left word. The pass supplies
the B-on-0 case. C on 0 either halts through A or returns to B
on that 0. This gives all states and finite tapes.
`lake build Narrow2Batch` checks the executable and proof with only
`propext` and `Quot.sound`. On all 6,152 choices of state, head and
words of lengths 1 to 7, the decider agreed with direct simulation
for 1,500 steps (4,322 halts, longest halt 346 steps).

## 28. #55, a weight on arbitrary pass contexts [lean]

`1LA0LB_0LC0RD_0RA---_0RB1RD` (3,746,275,617) is decided by
`Decidability.M4N2.Narrow.N55.decided` in
[`Narrow/N55/`](../../lean/Decidability/M4N2/Narrow/N55/).
Here the same approach as §27 closes an infinite set of contexts.

**Pass.** Read the left word nearest first, with A on the first
symbol and a 1 waiting on the right. A return in B or D over that
1 writes 0 or 1 and moves right to D. Including the bit just written,
the pass is

```
f(0w)   = 1 f(w)
f(100w) = 001 f(w)
f(11w)  = 000 w.
```

All other cases halt or enter A on the blank left end. At A on a
blank right end, w becomes `0 f(w)`. After the first pass we may
strip that 0 and iterate `t(w) = 1 f(w)`. As in §27, let X and Y
denote termination of the f and t iterations. Three useful laws are

```
Y(w) → Y(100w)       t(100w)  = 100 t(w)
Y(w) → X(000w)       f²(000w) = 000 t(w)
X(w) → Y(0w)         t²(0w)   = 1000 f(w).
```

**Contexts.** Write P for X or Y followed by any finite string
of f and t, applied right to left. We want `P(w)` for every P.
For example `Yft(w)` means Y(f(t(w))). To remove the three possible
input blocks 0, 11, 100, find contexts A(P), B(P), C(P) such that

```
A(P)(w) → P(0w)     B(P)(w) → P(11w)     C(P)(w) → P(100w).
```

Here A, B and C give sufficient contexts and may admit several
choices. Directly from the pass rules and the three laws above,

```
A(X) = Xt     B(X) = Y    C(X) = Yft
A(Y) = X      B(Y) = X    C(Y) = Y
A(Pf) = Pt    B(Pf) = A³(P)      C(Pf) = A²(P)t
A(Pt) = B(P)f B(Pt) = A(C(P))   C(Pt) = C(P)t.
```

**Weight.** For either j in {f,t}, `A²(Pj) = B(P)j`. Substitution
gives three rules that only need B.

```
B(Pff)          = B(P)t
B(Ptf)          = B²(P)f
B(Pjf t^(n+1))  = B(B(P)j t^n)f.
```

Give f weight 1 and t weight 2. B never increases the weight.
In the last rule the inner calculation on P cannot increase its
weight by induction, so the input of the outer calculation is
lighter than the original by at least 3. Appending f still leaves
a saving. The first rule can preserve weight and the second saves
at least 2. At the base use `Xf = X` and `Yt = Y`. In particular
`B(X t^(n+1)) = B(Yf t^n)f`, and `B(Yf t^(n+1)) = B(X t^(n+1))f`,
both using shorter calculations. This proves `pair` by strong
induction on weight. A and C follow directly.

Now induct on the input word, universally over contexts. Removing
a block leaves a shorter word with a finite context. This proves
`safe`. On the machine, induction on the unprocessed right half
then gives the decision theorem for arbitrary states and tapes.
`lake build Narrow2Batch` checks the executable and proof with only
`propext` and `Quot.sound`. On all 6,152 choices of state, head and
words of lengths 1 to 7, the decider agreed with direct simulation
for 2,500 steps (1,919 halts, longest halt 76 steps).

## 29. #57 decided by a fixed point at 84 passes [Lean]

`0LB---_1LC1RB_0RD0LD_1LA0RB`, code 837505686. The machine
can make infinitely many trips to the right end. On a blank
with nothing further right in state B, read the left half
nearest first. An empty word or a leading 0 leads to repeated
growth by zeros. On `1w` a successful pass reaches B at the
next blank with `1G(w)` on its left. **If 84 such passes
succeed, every subsequent pass succeeds.** The count is sharp.

### Reducing the tape to a transducer

On the first step B writes 1 and moves left to C. Allow any
right suffix after that 1. In the following rules G starts in
C on the first 1 of `1w` and includes crossing the waiting 1
on its return. A missing case means the machine halts or goes
on forever within the pass. Stops propagate through calls.

```
G(1w)    = 00w
G(001w)  = 100 G(w)
G(000w)  = 1 L(w)

L(0w)    = 1 L(w)
L(1w)    = 00 P(w)

P(11w)   = 100 G(w)
P(10w)   = 1 L(w)
P(001w)  = 0000 G(w)
P(000w)  = 00 L(w)
```

Here P runs G twice. The rules for P follow from the first
symbol returned by G, so the double call is itself a finite
transduction. At `0001w` the first four tape steps launch the
first pass on w. Its return launches the second. At `0000w`
eleven steps take the machine to `000w` with an extra 1 waiting.
On three zeros with no remaining word this repeats forever.
The same escape occurs from zero, one or two zeros alone.
The other failure, `01w`, reaches A reading 1.

`Narrow/N57/Pass.lean` proves that every input has an outcome
by induction on the word. `Tape.lean` realizes all three
modes jointly on the tape.

### Checking the cutoff

Let D₀ be all binary words and Dₙ₊₁ the inverse image of Dₙ
under G, excluding failed passes. Thus Dₙ is the domain of n
successive passes. Compute each language by composing the
transducer with a DFA for the previous one and minimizing.
D₈₄ = D₈₅. A word in D₈₄ therefore has a successful pass to
another word in D₈₄, and a word outside it settles within 84
attempts.

The generator `decidability/docket4x2/growing/n57.py` minimizes
all 86 DFAs together, retaining one initial state per language.
This gives 2,557 states and 1,680 rows witnessing the inverse
images. A row pairs an input state and an output state for a
mode. Each rule follows its input and output labels from these
two states. The resulting states must agree when the rest is
copied, or form another checked pair for the next mode. The
checker also verifies all failing cases, the universal language
at root 0 and identical roots for 84 and 85. The generator and
minimizer are outside the trusted proof. `Check.lean` and
`Invariant.lean` justify the test, with the packed table checked
by `decide +kernel` in `Data.lean`.

For w = `1111001101111100111111101`, `sharp` proves membership
in D₈₃ and nonmembership in D₈₄. Direct simulation from B at
the blank with `1w` to its left halts on step 6,503. Removing
the final three bits of w gives a nonhalting instance.

### All starts

`Frontier.lean` proves nonhalting for the two kinds of infinite
growth at B and for the eleven-step escape. `Decided.lean`
handles an arbitrary right half by induction. At B each 1
takes one step to the right and each 0 launches a pass across
that cell. Every other starting state reaches B or halts in
bounded time. Run `cd lean && lake build Narrow2Batch`.
The decider, correctness proof and sharpness theorem depend
only on `propext` and `Quot.sound`.

## 30. #49 decided by ignoring a growing gap [Lean]

`0LB---_0RC1LC_1RD1LD_1LA0RD`, code 831617313.
Start in A reading 0 with word w to its left, nearest cell
first. A pass returns to the cell on the right in D with a
new left word F(w), halts, or escapes. In particular with
w = 1 alone, five steps restore the start with an extra 1 on
the right. The return rules, with stops propagated, are

```
F(ε)       = 10
F(0w)      = 10w
F(10w)     = 0 F(1w)
F(111w)    = 0100w
F(1100w)   = 0100 F(w)
F(1101w)   halts
```

Trailing blanks may be implicit. In particular 11 and 110
act as 1100. At D on a blank with `0w` to the left, the
machine writes 1 and launches this pass on w. The waiting
1 gives a new visit with `0F(w)` to the left.

Write B(n,w) = `1 0^n 100 w`. The crucial equation is
F²(B(n,w)) = B(n+1,F(w)). Thus a finite sequence of passes
ending in a stop on w gives such a sequence on B(n,w) for
**every** n. This is `through` in `DScan/Growing.lean`.
Also F²(`1 0^n 11 w`) = B(n+1,w). Now induct on the input
word w, proving the result for w and for all `1 0^n w`
together. The two equations handle the recursive cases,
even though the gap grows each time.

`Narrow/DScan/` contains the common tape lemmas for #49
and #50. Once the passes end on all words, D on an arbitrary
right half is handled by induction on its length. Every other
state reaches D or halts in at most three steps. Run
`cd lean && lake build Narrow2Batch`. The decider and proof
use only `propext` and `Quot.sound`.

## 31. #50 decided by reading 011 as one block [Lean]

`0LB---_1RC1LC_1RD0LD_1LA0RD`, code 842973857.
Use the same D frontier and A scan F as in §30. The changes
at B0 and C1 produce a double call. Write T(w) = F(1w).

```
F(ε)    = 11             F(0w)  = 11w
F(11w)  = 011 E(w)       T(0w)  = 0 T(w)
E(1w)   = F(w)           E(00w) = F(F(w))
```

E stops on ε, 0 and 01w. In addition to the five-step
escape of §30, F on 11 alone repeats after nine steps with
an extra 110 on the right. All these relations are proved
on the tape in `Narrow/DScan/Pass.lean` and `N50/Rules.lean`.

### Two tests

A(w) asks that iteration of F on w eventually stop. B(w)
asks the same for T. The induction principles behind them
are `Done` and `Again`. From B(w) one gets A(1111w), since
two passes on 1111w give 1111T(w). Conversely A(w) gives
B(0ⁿ11w) for all n, since T sends that word to 0ⁿ⁺¹11F(w).

Starting with A or B, append operations F, T, E and Q, where
Q(w) = E(0w). The rightmost operation runs first. A stop
satisfies every remaining test. For a stack P let Z(P), J(P)
and K(P) be sufficient tests on w for P to accept 0w, 11w
and 011w respectively. The following table gives examples.

| P | Z(P) | J(P) | K(P) |
| --- | --- | --- | --- |
| A | BE | BE | B |
| B | B | A | A |
| SF | J(S) | K(S)E | L(S) |
| ST | Z(S)T | K(S)F | K(Z(S))F |
| SE | SQ | ST | always |
| SQ | SFF | always | L(S)E |

Here L(S) = K(SF) tests S on 1111w. In particular
L(SF) = K(S)T, L(ST) = K(K(S))E and L(SE) = K(S)F.
The remaining L cases are immediate from the rules above.

Give A, F, Q cost 1, T cost 2, and the rest cost 0. Z and K
add at most 1, J and L at most 2. Reading 011 by Z then J
would give a bound of 3, too large for the nested calls. The
direct rules prove the bound of 1 in a joint induction on
twice the stack cost, plus 1 for L (`N50/Stack.lean`).

Finally remove one letter at a time for every stack. The
single 1 uses the same rules without needing a cost bound.
The empty input needs a separate induction as F(ε) = 11.
On 11 only a pending T needs another test on 11, and K
leaves it with strictly smaller cost. This proves termination
for every stack, hence A on every word. Build with
`cd lean && lake build Narrow2Batch`. The decider and proofs
use only `propext` and `Quot.sound`.

## 32. #48 has the same growing-gap recurrence as #49 [Lean]

`0LA1RB_1LC1RC_1RD0LC_0RA---`, code 765215441.
This time start in D on 0, with word w on the right and a
1 waiting on the left. Include crossing that 1 in the scan.
On return C faces the next cell on the left with **0F(w)**
on the right. Removing the extra zero gives exactly the
function of §30. The rules are realized in `N48/Tape.lean`
for the original transition table.

For instance the 111w case takes 14 steps. In the 1100w
case, four steps launch the scan on w with 1101 waiting
beyond its first 1. On a return, ten more steps give the
result 00100F(w). In the 10w case five steps launch the
scan on 1w with one additional 1 waiting, so the final
crossing adds a zero. The same five steps on 1 alone give
the escape to the right.

The shared induction is in `DScan/Growing.lean`. At C on
the blank left end with 0w to the right, one step launches
the scan, so `Finishes w` settles this start. Induct on the
unprocessed left half for other starts in C. State B reaches
C in one step. State A scans zeros to the left until it
reaches B or escapes. State D halts or goes to A.

`N48/Decided.lean` and `N49/Decided.lean` both use
`Growing.total`. Run `cd lean && lake build Narrow2Batch`.
Both deciders and proofs use only `propext` and `Quot.sound`.

## 33. #53 decided by a prefix cover and a growing wall [Lean]

`0LB---_0RC0LC_1LA0RD_1LB1RD`, code 830913623.
At D on a blank with blank right half, read the left word
nearest first. A leading 0 leads to repeated growth by zeros.
A leading 1 launches a pass T on the rest of the word w.
A successful return gives the next visit with left word 1T(w).

### The pass

T starts in B on a 1, R in A on a 0. Both act on the word to
their left and return in D. F starts in B on the first cell of
its nonempty input with an extra 1 waiting on the right, and
includes crossing that 1 on the return. The successful cases are

```
T(1w)    = 00w              F(0w) = 00w
T(000w)  = 100 R(w)         F(1w) = 1 T(w)
T(001w)  = 1 T(F(T(w)))     R(0w) = 1 R(w)
                            R(1w) = F(T(w))
```

Every operation adds exactly one bit on success. In the nested
case T(001w) the final call acts on a word one bit shorter than
the input. Induction on length shows that a scan returns, halts,
or reaches A on blank with nothing further left, which repeats
after three steps. `N53/Stream.lean` presents the rules one bit
at a time using two more operations U(w) = T(0w), K(w) = T(00w).
`Tape.lean` and `Total.lean` realize them on the machine.

### The repeating prefix

Let p = `0000100010010010011111001100000010001000011111111`
and z = `1001110000111000`. Then T¹⁶(pw) = pzw for every w.
`Wall.lean` proves this by running the prefix evaluator on 16
pending T operations. They finish before reaching w. This
proves nonhalting for a visit on 1pw.

### Reaching it

Every continuing sequence of T passes reaches a word beginning
with p. The generator `decidability/docket4x2/growing/n53.py`
found a cover of 564 prefixes, ordered from p to the empty word.
Each is a sufficient condition for reaching p or running out of
successful passes. Each row after the first gives up to four
earlier prefixes that cover every possible output of a pass
on any extension of the row's word.

The checker evaluates the known input prefix, giving an output
prefix and a residual stack. If the output is still too short
to hit one of the earlier prefixes it checks both values of
the next input bit. A nonempty stack cannot succeed on empty
input. To bound the search the checker keeps only the last
seven operations of a residual stack, since every result of
the full stack is a possible result of that suffix on some
input. Failure to establish coverage within 13 splits rejects
the row. Exhausting the prefix evaluator's fuel also rejects it.
`Stream.lean` proves correctness of the evaluator, `Cover.lean`
that of the row test. `Data.lean` checks the packed certificate
by `decide +kernel` in groups of 16 rows.

Induction on the unexamined right half gives the other starts
in D. The two scans and the transitions into them cover A, B,
and C. Build with `cd lean && lake build Narrow2Batch`. The
decider and correctness theorem use only `propext` and `Quot.sound`.

## 34. #36 by a six-state weight on pairs of returns [Lean, decided]

`---0LB_1RC1LD_1LA0RD_1RC1RA`, code 70622042. The proof in
`Decidability/M4N2/Narrow/N36/` works for every state and finite tape.
Write the left word nearest first and put P(x) = 101x.

**The scan.** Start in A on 11w, counting the current cell. At the
first unprocessed cell on the right, the possible exits are C with
left word 101x, D with 0101x and A with 10101x. Denote them c(x),
d(x) and a(x). Processing a waiting 1 gives the operation T below.
The scan F also has a stopping outcome, propagated by T.

```
T c(x) = d(x)       T d(x) = a(x)       T a(x) = c(P(x))

F(ε)  = c(ε)        F(0w) = c(w)
F(1w) = stop        if F(w) stops or gives a(x)
      = c(01x)      if F(w) = d(x)
      = T² F(x)     if F(w) = c(x).
```

Indeed A on 111w takes three steps to A on 11w with a 0 waiting
on the right. C on that 0 with left word 101x takes four steps to
A on 11x with two 1s waiting. This gives the nested rule. In general
from A on 1w each leading 0 of w takes three steps and leaves a 1
waiting. Reaching the blank left end this way gives a glider.

**The weight.** Read w from its far end starting in color 0, adding
the indicated weight for each bit. Write W(w) for the sum and
M(w) for the sum with the bonus for the final color.

```
color       0  1  2  3  4  5
next on 0   0  0  3  0  0  0
next on 1   1  2  4  5  4  2
add on 0    0  5  0  0  0  0
add on 1    1  1  1  1  1  2
bonus       8  0  3  3  0  0
```

For F(w) = q(x) the entry of `credit` in
`Cost.lean` at q and the two colors is positive and bounds
W(x) − W(w) by 5 minus the entry. Lean checks the inequalities
for the rules on all colors. The entries for c are at least 5
whenever positive, so W(x) ≤ W(w) on a c return. Both calls in
F(1w) therefore have smaller weight than 1w. Two c returns
F(w) = c(x), F(x) = c(y) satisfy M(P(y)) < M(w), by the bonus
inequality `drop_check`.

**The right end.** On blank tape a(x) halts immediately and d(x)
halts in thirteen steps. From c(w) on blank the next outcome is
T² F(w), so the only further c visit comes from F(w) = d(x) and
is c(P(x)). From c(P(x)) the rules give the next c visit only if
F(x) = c(y) and F(y) = c(z). It is c(P(P(z))), which replaces x
by P(z) and strictly decreases M. This settles the right end.
Induction on the unprocessed right half then covers A, C and D,
and B goes to C or D in one step.

Build with `cd lean && lake build Narrow2Batch`. The decider and
its correctness theorem use only `propext` and `Quot.sound`.

## 35. #43 reduced to jumps on digits

[lean] [open] `---1LB_0LA1RC_1RD0LC_0RC1LA`, code 244127965.
Files in [N43](../../lean/Decidability/M4N2/Narrow/N43/).

**The scan.** D(w) starts in C on a zero with right half 0w.
A return reads the first untouched left cell. Write b(x) for a
return in B with 101x on the right, and c(x) for C with 0x there.
Write H(b(x)) = 001x and H(c(x)) = 0x. Then

```
D(01x) = b(1x)
D(1x)  = c(H(D(x)))
D(00x) = b(01y)        if D(x) = b(y)
D(00x) = c(H(D(y)))    if D(x) = c(y).
```

D on the empty word or a single zero escapes right. The length
of H(D(x)) is |x|+2 on every successful return, so both calls
in the nested rule are smaller. Induction on the remaining left
half suffices until reaching blank tape on the left. There b
halts via A and c(y) restarts on y, which begins with 00.

**The open problem.** Drop the initial 00 of a restart word.
Keep the leading zeros and the first 1. In the rest encode 1 as
digit 0 and 01 as digit 1. On a lone 0 cut the word just before
that cell. The [projection](../../lean/Decidability/M4N2/Narrow/N43/Digits.lean)
counts all such unpaired zeros in the tail. Each restart either
lowers that count or acts on the cut word by A below. Conversely
[every digit jump lifts](../../lean/Decidability/M4N2/Narrow/N43/Exact.lean)
to a restart without unpaired zeros.

```
F(1x)  = 10x           F(0x)  = 0 F(x)
D'(1x) = 0x            D'(00x) = 1 D'(x)
S(x)   = 0 A(x)        S(0x)   = 11 D'(x)
A(1x)  = S(F(x))       A(00x)  = S(A(x))
```

S takes the first rule on an even number of leading zeros and
the second on an odd number. A missing result ends the iteration.
The goal `DigitTermination` is accessibility on every finite digit
word for the relation A(x) = y, written `Jump y x`.

**Two constraints.** [Prefix.lean](../../lean/Decidability/M4N2/Narrow/N43/Prefix.lean)
proves that every jump has form p1u → q00u with 1 occurring in q.
Give 0 weight one and 1 weight two. Then q is one unit lighter
than p1, and the whole word grows by one unit. The rightmost
changed digit, read from the unchanged suffix, goes from 1 to 0.
This alone leaves open a descent with unbounded length.

[Witness.lean](../../lean/Decidability/M4N2/Narrow/N43/Witness.lean)
certifies 25 consecutive jumps on 95 digits. The 14 checkpoints
split 66,264 steps of the derivation checker. Each equality is
checked by the kernel. Build with `cd lean && lake build Narrow2Batch`.
The conditional decider and proofs use only `propext` and `Quot.sound`.

[ran] As an independent check, start in C over a blank, left
empty, with `000` followed by `expand witness` on the right
(138 cells including the three zeros). Direct simulation matches
the initial visit and all 25 restarts cell for cell, then halts
at step 202,662 including the halting transition.

## 36. #38, pairs of returns on three digits

[proved in Lean, reduction] `---1LB_1RC0LD_0RB0LD_1LA0LB`,
code 263038418. The remaining question is termination of one
iteration. No bound on the number of returns is assumed.

**One return.** [BDScan](../../lean/Decidability/M4N2/BDScan)
handles #38 and #19 together. Start B on 0, with right word w,
and follow the scan until it moves left across that cell in B or D.
On #38 the rules for the return R are

```
R(1w)  = B 00w
R(01w) = B 110w
R(00w) = B 11x     if R(w) = D x
       = flip(q) 0y if R(w) = B x and R(x) = q y.
```

Every return adds one cell, so the nested call on x is smaller
than the call on 00w. An empty word or a lone zero reaches the
infinite rightward scan. At a blank left edge D halts via A.
B restarts, except that we can stop on `00110001w`. In 27 steps
this returns to B at the blank left edge with `001100010w`.
Away from the blank edge a return consumes a left cell.
These arguments cover all states and all finite tapes.

**Two returns.** [Pair.lean](../../lean/Decidability/M4N2/Narrow/N38/Pair.lean)
encodes R(00w) by three outcomes W(w). These correspondences go
both ways.

| W(w) | R(00w) |
| --- | --- |
| go z | D 0z |
| high z | B 110z |
| low z | B 00z |

In particular, W(w) = go z iff R(w) = B y and R(y) = B z for
some y. [Wall.lean](../../lean/Decidability/M4N2/Narrow/N38/Wall.lean)
proves that pairing preserves accessibility even if the drift
prefix first occurs halfway through a pair.

**Three digits.** [Clean.lean](../../lean/Decidability/M4N2/Narrow/N38/Clean.lean)
counts overlapping occurrences of 111. W never increases the count.
If it stays equal, cutting before the first triple commutes with
W. Induct on the count and then on accessibility of the cut word.
After appending one blank, a word with no triples is a sequence of
the digits 0, 1, 2 denoting 0, 10, 110. Appending that blank commutes
with every successful W and cannot introduce the drift prefix.

[Digits.lean](../../lean/Decidability/M4N2/Narrow/N38/Digits.lean)
proves both directions of the digit rules. In the following display
A = 00, B = 2 and D = 001 are strings of **digits**. Raising the
first digit by one applies K to the result.

```
K(go z)   = low z
K(high z) = go Bz
K(low z)  = go Az

E(01w) = go D0w
E(02w) = go D1w
E(1w)  = K(E(0w))
E(2w)  = K(E(1w))
E(00w) = high z    if E(w) = go z
       = go Dz     if E(w) = high z
       = K(E(z))   if E(w) = low z.
```

Only go z continues, replacing the whole word by z. Stop before a
step on a word whose bit encoding starts with `00110001`. This
includes both digit prefixes `002001` and `002002`.
[Exact.lean](../../lean/Decidability/M4N2/Narrow/N38/Exact.lean)
reduces the open goal to `DigitTermination` on (A|B)* D followed
by an arbitrary digit word. Every step on digits lifts to a pair
of real returns.

**A lower bound.** [Example.lean](../../lean/Decidability/M4N2/Narrow/N38/Example.lean)
certifies 12 paired returns from `02122012011`, including 11
from a normal word, then a D return. The corresponding 23-bit
word `01101011011001011001010` to the right of B on a blank
with empty left tape halts on step 1,505. The kernel checks the
return derivation and the time independently. Build with
`cd lean && lake build Narrow2Batch`.

## 37. #22 by paired returns and probes [Lean, decided]

`1LA0LB_0LC---_1LA0RD_0RD1RC`, code 3745629446. The proof in
[N22](../../lean/Decidability/M4N2/Narrow/N22/) works from all states.
Build with `cd lean && lake build Narrow2Batch`.

**Left scans.** Start in A looking at a word, nearest cell first.
A return to the right in D leaves 0 followed by the payload, a return
in C leaves 10 followed by the payload. Every nested call takes a
shorter input (Tape and Scan). At the blank right end, C with left
word 10x starts a scan on 10x. A D return with payload y reaches
the same situation on y, one cell longer. A C return starts a
rightward walk on blanks. Induction on the remaining right word
handles the interior.

Parse 0 and 10 as digits 0 and 1 until the first unpaired 1. A
return cannot increase the number of unpaired ones, including a
terminal 1. At equality it projects to the following rules (Digits).
Write A for Read, G(x) for A(1x), d and c for the two returns,
m(d x) = c x, m(c x) = d(1x). In digit notation put W = 1,
Q = 000, U = 001 and V = 01. Juxtaposition prepends digits.

    A(0x) = m(A(x))
    G(Wx) = d(Qx)
    G(0x) = d(Uy)    if A(x) = c y
          = d(Vz)    if A(x) = d y, G(y) = c z
          = m(G(z))  if A(x) = d y, G(y) = d z

**Two iterations.** The goal is termination of the D returns of G.
A U prefix passes D returns unchanged. A V prefix can persist
through a pair DC on the tail, a D return and then a C return.
Count V prefixes through U, stopping at W or Q. Neither return
increases this bound (Grade in Termination). Thus on Vx, induction
on accessibility for DC handles persistence, and switching to U
reduces the number of V prefixes needed on the tail.

A probe is G(Qx). Its payload is S(i,y) = W^i UWy with y of smaller
mass than x, counting 0 as one and 1 as two. Probing S always
returns in C if it returns at all. These facts give termination
on Q and W by mass induction. They also settle the case of Ux
when G(x) returns in C and the next probe returns in C, giving
W followed by an S.

**Why DC terminates.** Every payload has a prefix V^n followed by
W, Q or U. On these words D preserves the bound n, and C lowers
it for positive n (Depth in Prefixes). At zero, a pair produces S.
No pair starts on S(0,x). On S(i+1,x) the pair gives S(k,y) exactly
as prescribed by a response R(i,x) = (k,y) of a probe on S(i,x).

Response, Beta and Alpha derive the rules for the tails. In
particular, R(i+2,x) has index zero. Every response tail is an S,
Alpha = WWQ, Beta = WUQ or Gamma = WQ followed by S, with arbitrary
remaining input. Call these terms. On a term the response index
is at most two (Bounds). S and Alpha give zero at low indices,
and Gamma gives one with an S tail. The exceptional case is Beta.
There the probe returns in D with positive index, and its tail is
an S or one of Alpha, Beta and Gamma applied to a term. On such
tails x, R(0,Beta x) can only leave an S or two leading ones
(`R.zeroBeta` in Two). Pairs uses this to terminate the two
possible continuations on Beta, completing the DC argument.

## 38. #42 by right scans [Lean reduction, open]

`0LB---_0RC0LD_1RB0LA_1LB0LC`, code 831019673. Build
[N42](../../lean/Decidability/M4N2/Narrow/N42/) with
`cd lean && lake build Narrow2Batch`.

**Frontier.** Start in B on 00x, scanning right. A return to
the cell on the left in state B, D, C or A leaves 0, 1, 2 or 3
leading zeros respectively before a payload y. Every scan either
returns or settles by induction on the length of x. The length of
y including the leading zeros is exactly |x| + 2. At the left end
take the left half to be a single 1 followed by blanks. B and D
restart on y, C restarts on 0y and A halts. Settling all such starts
suffices by induction on the length of the left half (Decided).

**Digits.** Parse 0 and 10 as digits 0 and 1 up to the first
unpaired 1. The count of unpaired ones, including a terminal 1,
cannot increase. At equality the projected return H is given by
these rules, where J increments the tag in the order b, d, c, a.
Unspecified cases have no return.

    H(01x) = b 1000x
    H(1x)  = J H(0x)
    H(00x) = W H(x)
    W(b y) = b 1y
    W(d y) = J H(y)
    W(c y) = b 0000y

Conversely every digit return lifts with any suffix. Thus termination
of the raw restarts is equivalent to termination of the digit
restarts with the same rule for each tag (`termination_iff`).
`decided_of_digits` gives the all-start decider conditional on the latter.

**Arbitrarily many restarts.** Put A = 11, B = 0000, L = 1000,
K(x) = H(Bx). If K(x) = b y then K(Ax) = b By and K(Bx) = b Ay.
So K flips every A and B in a prefix. A leading B takes one restart
to y, a leading A takes two via Lx. As K(0001x) = b AA000x,
a nonempty string of blocks followed by 000 and n ones allows at
least n restarts. Each round drops the first block, flips the others
and appends two As while using up one of the n ones (Blocks).
