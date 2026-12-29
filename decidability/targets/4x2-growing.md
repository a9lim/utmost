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

Nothing yet.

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
