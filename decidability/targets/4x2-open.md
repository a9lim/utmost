# The 49 open (4,2) machines of the span-10 list: what they compute

A hand analysis, 2026-12-25, of the 49 machines that
[`../data/4x2_open_span10_search_partial.tsv`](../data/4x2_open_span10_search_partial.tsv)
still lists as `open`: what each one does in macro-steps, whether its example
start halts, what its halting set looks like, and whether a closed regular set
plus a lexicographic rank ([`../../lean/Utmost/Rank.lean`](../../lean/Utmost/Rank.lean))
can exist for it. Machines are numbered #1 to #49 in the file's order
(section 9 has the full table). The scripts in
[`../open4x2/`](../open4x2/) reproduce every numerical claim.

Marks used throughout:

- **[P]** proved by an argument given here (elementary, not formalized);
- **[N]** verified numerically only, with the range stated;
- **[C]** conjecture or expectation.

Conventions: configurations are written `q: left [head] right` with blank
tails implicit; `1^n` is a block of `n` ones; `L` and `R` are the words left
and right of the head read **from the head outwards**. "Fuel" means input
cells that a macro-step uses up and cannot make again.

## 0. Headline

1. **It is not all counters and comparisons.** 16 of the 49 hold a unary
   number on the tape, multiply it by **3/2** (14 machines), **4/3** (#34) or
   **5/3** (#27), and halt on the remainder of the division. This is the
   arithmetic of `n ↦ (3n + c)/2`. Their halting sets are sets of the form
   "`k` exceeds the 2-adic valuation of `z + c`" and are not regular
   (section 5). Of the other 33, 18 are binary counters and 15 multiply by an
   integer (2, 3 or 4).
2. **None of them is Collatz-like in the sense that matters.** In every one
   of the 16, one of two things holds **[P]** for the loops analysed here:
   - each multiplication uses up a cell of the input (13 machines), so the
     number of multiplications is at most the size of the start; or
   - the loop needs no input (#2, #4, #27), but only **one** residue class
     goes round again, so from a number `y` it stops after exactly `v_p(y)`
     rounds.
   A hard machine would need two residue classes that both go round without
   fuel. No machine in the list has that. Nearest misses: #34 (two classes go
   round, both need fuel) and #27 (one free class, one that needs fuel).
3. **What does change for this cell: the certificate, not the mathematics.**
   For #2, #4 and #27 **no rank of the present kind can exist, whatever
   closed regular set is used [P]** (section 6). Every configuration of the
   loop halts, but after `v_2(n + 3)` rounds (`v_3(2m + 5)` for #27), and a
   lexicographic tuple of weighted-automaton values cannot fall along chains
   of that shape. A (4,2) decision needs one more ingredient for these three:
   a rank that can read a p-adic valuation, or a certificate over macro-steps.
4. **A flag for the weak model only.** On the right half-tape `1^∞` (not
   finite support, so out of scope here), #34 halts iff the orbit of
   `y ↦ ⌊4y/3⌋` meets `1 mod 3`. Whether every orbit does is a question of
   Mahler's kind and I cannot prove it; all `10 ≤ y ≤ 2·10^7` stop within 40
   steps **[N]**. With finite support the orbit is cut off after as many
   steps as there are ones, and the rank search finds a rank.
5. **Example starts:** 47 halt, between 4,020 and 16,208 steps, just over the
   survey's cap of 4,000 **[N]**. #34 and #36 never halt **[P]** (their fuel
   runs out first). The three starts the sweep left unresolved (#12,
   #20, #21) halt at 348,478, 349,518 and 351,580 steps **[N]**.
6. **Rank probe** (`utmost rank`, 150 s a machine): 36 found, 10 "no rank"
   within the search's bounds, 3 timeouts. The three proved impossible are
   among the 10. Nothing was emitted to Lean.

| Group | Machines | What is held | Halting turns on | Regular? | Rank |
|---|---|---|---|---|---|
| Counters (18) | #9 #18 #19 #22 #24 #25 #29 #33 #38–#41 #43–#45 #47–#49 | a binary counter, linear space | overflow against a block of fuel | not analysed | found for 16; #18 timeout, #48 none found |
| Integer multipliers (15) | #1 #5 #6 #11 #12 #16 #17 #20 #21 #30 #31 #32 #35 #42 #46 | `z ↦ az + c`, `a ∈ {2,3,4}`, one step per fuel cell (#32: also free, at most twice running) | residues that a finite automaton can track | regular on the families analysed **[P]** for #35, **[C]** otherwise | found for 8; none found for 5; 2 timeouts |
| 3/2 with fuel (12) | #3 #7 #8 #10 #13 #14 #15 #23 #26 #28 #36 #37 | `y ↦ 3y/2` while `y` even, one step per fuel cell | `k > v_2(y)` | **no [P]** | found for 11; #36 none found |
| 4/3 with fuel (1) | **#34** | `y ↦ ⌊4y/3⌋`, two live classes | orbit meets `1 mod 3` within the fuel | **no [P]** | found (14 levels) |
| 3/2 without fuel (2) | **#2 #4** | `y ↦ 3y/2` while `y` even | always halts, after `v_2(y)` rounds | the loop family is; the full set is not analysed | **impossible [P]** |
| 5/3 without fuel (1) | **#27** | `u ↦ 5u/3` while `3 ∣ u`, then one fuelled class | residue of `u / 3^{v_3(u)}` | **no [P]** | **impossible [P]** |

**Answer to the question behind the task.** Nobody had looked: a third of
the list does Collatz-type arithmetic, with multipliers 3/2, 4/3 and 5/3.
But in this list it never becomes a Collatz-type *problem*: every
multiplying loop ends by itself, through fuel or through a valuation. Four
states do not seem to leave room for a second free branch **[C]**. What the list does show is that the present
certificate cannot close the cell even where the mathematics is easy.

## 1. How things were checked

- **By hand [P]:** the macro rules of #2, #4, #26, #27 are derived from the
  transition tables in the sections below. Those of the other rational
  machines were derived the same way and are stated without the derivation.
- **Models against machines [N]:** `open4x2/macro.py` holds each rule set as
  a function that never looks at the transition table, and compares it with
  the machine on a whole family: for the fuelled machines every unary number
  up to 12 against every fuel word of length ≤ 9 (5,632 to 6,656
  configurations a machine); for #2 and #4 all `a < 40`, `b < 80`; for #27
  all `m < 400`. Runs go to 10^6 steps, and to 2·10^8 if the model says the
  run halts. **0 mismatches for all 17 machines modelled** (#2, #3, #4, #7,
  #8, #10, #13, #14, #15, #23, #26, #27, #28, #34, #35, #36, #37). "Never
  halts" is a cap in this check, not a proof; the proofs are the rules.
- **Single runs [N]:** every example start (10^6 steps), and one or more
  traces per machine read phase by phase (`open4x2/phases.sh`).
- **Free-loop probe [N]:** `open4x2/unary.py` runs every state and head
  symbol on eight shapes (`1^n`, `0 1^n`, `(10)^n`, `(10)^n 1`, each on
  either side of the head), `n ≤ 64`, and reports halting runs that touch
  more than five times the cells they started with. Among starts of 16 cells
  or more, only four machines show any: #27 (up to 22.7 times), #2 and #4
  (19.1), where the ratio grows with the valuation, and #32 (8.1, three
  doublings and no more, section 3). #16, #17 and #30 show growth
  exponential in `n` at small `n`; there the ones are the fuel.
- **Rank probe:** `open4x2/rankprobe.py`, results in `open4x2/rankprobe.tsv`.

Everything above was run in this session. Nothing was run longer than about
three minutes, and no survey was rerun or widened.

## 2. Counters (18 machines)

**#19 `---0LB_1RC1LB_1RA1RD_0LB0RC`, by hand [P].** Cells alternate between
"always 1" and a counter bit. `B` walks left to the first 0 and sets it; `C`
and `D` clear the bits on the way back. On overflow the counter grows by one
bit and one cell of the block on the far side is used up; `A` reading 0
halts when that block is gone. Space is linear and time doubles with each
fuel cell.

The same shape was read off one trace each for #22, #24, #25, #29, #38, #39,
#40, #41, #43, #44, #45, #47, #49 **[N]** (in #47 and #49 the fuel is a run
of zeros before an end marker). #9, #18, #33 and #48 are counters of other
layouts, identified by scaling **[N]**: adding one fuel unit to the example
start doubles the time (#18: 4,056, 8,148, 16,336, 32,716; #48: 6,290,
12,471, 24,800, 49,421) and adds a fixed number of cells; for #9 and #33
one unit of two cells multiplies the time by 4.

There is no multiplication and no division of an unbounded number in these.
The rank search finds ranks for 16; #18 times out and #48 returns "no rank"
after ten levels. A rank should exist for both **[C]**: the counter value is
an exponential positional sum, which a weighted automaton computes.

## 3. Integer multipliers (15 machines)

Each holds a block `z` and replaces it by `az + c` once per fuel cell. The
laws below were read from traces **[N, one trace each]** unless marked.

| # | Law | Fuel | Test |
|---|---|---|---|
| #1 | `n ↦ 2n + 1` | a 1 of the left word | halts when the left ones run out |
| #5 | `z ↦ 3z + c` | zeros of a gap, then a `11` | `z mod 3` (states `A`,`B`,`C` erase in turn) **[P]** |
| #6 | `k ↦ 2k` | a 1 on the right | — (erases the tape, then halts) |
| #11 | `z ↦ 3z + 3`, then `+5` | a `100` | end of the word |
| #12, #20 | `z ↦ 2z + 3` | a 1 on the right | end of the word |
| #16 | `g ↦ 4g + 2` | three 1s | `D:[0]1 0^u 1^v` halts iff `v ≡ 2 (mod 3)`, `1 ≤ u ≤ 20`, `v ≤ 12` **[N]** |
| #17 | `g ↦ 2g + 3` | two 1s | same family halts iff `v` even, `v ≥ 2`; `1 ≤ u ≤ 4`, `v ≤ 12` **[N]** |
| #21 | `k ↦ 2k + 1` | a 1 on the right | — |
| #30 | `z ↦ 2z + 5` | two 1s | parity of the count |
| #31 | `k ↦ 3k + 1` | two zeros of a gap | gap odd: halts when the gap is 1; gap even: blocks merge **[P]** |
| #32 | `m ↦ 2m + 3` (free), other constants with fuel | exchange of 3 cells for 6 | `m mod 3` **[N]**, see below |
| #35 | `z ↦ 2z + 4` | a `11` | parity of `z` **[P]**, model checked **[N]** |
| #42, #46 | `n ↦ 2n + 6` | a `001` | parity (states `A`,`B` erase alternately) |

**Why these are easy [P].** An affine map with integer multiplier acts on
residues: `z mod p` determines `(az + c) mod p`. So a finite automaton
reading the fuel word can carry the residue that the next test will see, and
on a family "one block, then a fuel word" the halting set is regular. For
#35 this is the whole story on `D:[0]0^{z−1}w`: a `11` halts iff `z` is odd,
otherwise `z ↦ 2z + 4`, and a `1 0^a` adds `a + 3`. Division is what breaks
this: `(3z/2) mod 2` needs `z mod 4`.

**#31 by hand [P].** `B` fills zeros with ones; on the block it erases one 1
per round trip while `A` clears the fill, and each round restarts three
cells further left, so `k` ones give `z ↦ z + 3(k − 1)`. At the last 1 the
block is rebuilt beyond a gap two cells shorter, with `3k + 1` ones. The
example: blocks of 4, 13 and 40 ones across gaps of 5, 3 and 1, then `D`
reads a 1 and halts.

**#32 is the integer sibling of #27 [N, one trace and the family below].**
On a solid block, `R(m; n)` (head on a 1, `m` ones to its left, `n` to its
right) goes to `R(m − 3; n + 6)`. At the left end `m = 1` halts, `m = 0`
runs away leftward unless the left word stops it, and `m = 2` restarts
without fuel as `R(n + 3; 4)`: `m ↦ 2m + 3`. But `2m + 3 ≡ 1 (mod 3)` when
`m ≡ 2`, so a free restart leads straight to the halting class. `B:1^n[0]`
halts iff `n ≢ 0 (mod 3)` for `n ≤ 40`, after at most three passes (20, 41,
82, 165). This is the integer principle at work: the loop is free, and it
still cannot run long.

**Slow halters.** #12, #20 and #21 double once per fuel cell, so a start of
`n` cells runs for about `4^n` steps: the three unresolved span-10 starts
take 3.5·10^5 steps, and `C:[1]1111111101` for #12 takes 1,396,027 **[N]**.

**Ranks.** Found for #12, #16, #17, #20, #21, #30, #31, #35; "no rank" for #1,
#11, #32, #42, #46; timeouts for #5, #6. Nothing in the mechanisms forbids a
rank: the fuel count falls at every multiplication and is never restored.
#42 and #46 gave up after one closed set, so the likely gap is the closed
set, not the rank **[C]**.

## 4. The fill-and-return family: #26 in full, and its relatives

**#26 `---0LB_0LC1LA_0LD0LD_1RD1RB`.** `A0` halts, `A1→0LB`, `B0→0LC`,
`B1→1LA`, `C0→0LD`, `C1→0LD`, `D0→1RD`, `D1→1RB`.

Write `F(z; w)` for `D:[0]0^{z−1}w` with blank left: `D` is about to fill `z`
zeros with ones and then meet the word `w`, which starts with a 1.

- **`w = 1 0^a …` [P].** `D` passes the 1, `B` reads 0 and turns, `C` erases
  the 1, and `D`, `B`, `C` then erase the fill one cell per round until `D`
  lands on the blank left of it and starts again. Result: `F(z + a + 2; …)`.
- **`w = 1 1 w'` [P].** `B` reads 1 and turns as `A`. Going left, `A`
  erases and `B` keeps, cell by cell. The first blank is reached by `A` when
  `z` is odd: **halt**. When `z` is even it is reached by `B`, which steps
  two cells further and restarts `D`. The tape is now four zeros, then
  `(10)^{z/2}`, then `1 w'`: `F(4; (10)^{z/2} 1 w')`.
- Each `10` is the first case with `a = 1`, worth `+3`. So

  > `F(z; 1 1 w') → F(3z/2 + 4; 1 w')` for `z` even, halt for `z` odd.

With `y = z + 8` this is `y ↦ 3y/2`, halting when `y` is odd. One 1 of `w`
is used per multiplication; the pairs laid down are `10`, never `11`, so
they make no new tests. On a blank right `D` runs right for ever.

**Halting set on `D:[0]0^{z−1}1^{k+1}` [P]:** halts iff `k > v_2(z + 8)`.
Checked for `z ≤ 41`, `k ≤ 14` **[N]**, and the model for all words of
length ≤ 9 **[N]**.

**Example `A:[1]100111111` [P].** It reaches `F(4; 1 0 0 1^6)` in 3 steps;
then `z` = 4, 8, 16, 28, 46, 73, and 73 is odd. A `1 0^a` phase from `z`
costs `4z + 3` steps, a `11` step from even `z` costs
`(3z² + 17z + 10)/2`, and the halting test `2z + 4`. Total 3 + 19 + 169 +
525 + 1,419 + 3,570 + 150 = **5,855**, the simulated count.

**Relatives [P for the rules, N for the models].** Same `A`, `B`, `D` rows;
the `C` row and the turning cells change the constants.

| # | Canonical form | `11`, `z` even | `1 0^a` | Normal form | Example (`z` at each test) |
|---|---|---|---|---|---|
| #23, #26, #28 | `D:[0]0^{z−1}w` | `3z/2 + 4` | `z + a + 2` | `y = z + 8` | 4, 8, 16, 28, 46, 73 (#26) |
| #7 | `D:[0]0^{z−1}w` | `3z/2 + 5` | `z + a + 2` | `y = z + 10` | 6, 14, 26, 44, 71 |
| #37 | `C:[0]0^{z−1}w` | `3z/2 + 3` | `z + a + 2` | `y = z + 6` | 10, 18, 30, 48, 75 |
| #35 | `D:[0]0^{z−1}w` | `2z + 4` | `z + a + 3` | integer, section 3 | — |

In all of them `z` odd at a `11` halts, and the halting set on
`[0]0^{z−1}1^{k+1}` is `k > v_2(y)` (#23, #28, #7: `z ≤ 25`, `k ≤ 9`; #37:
`z ≤ 25`, `k ≤ 12` **[N]**).

**Not covered:** a non-blank left word. The fill moves two cells left at
every restart and reads what is there; I did not work out those cases.

## 5. The other fuelled 3/2 machines, and #34

Rules **[P]** (derivations as in section 4, not reproduced), models **[N]**.
`a` is the number of zeros before the next 1 of the fuel word.

| # | Configuration | Rule | Normal form |
|---|---|---|---|
| #13 | `B:[0]0^{z−1}w` | at each 1 of `w`: `z` even halts, `z` odd `↦ (3z + 3)/2` | `y = z + 3` |
| #14 | `D:[0]0^{z−1}w` | at each 1 of `w`: `z` odd halts, `z` even `↦ 3z/2 + 2` | `y = z + 4` |
| #10, #15 | head on a 1, `1^n` to its right, `L` to its left | `n + a` odd halts, else `n ↦ 3(n + a)/2 + 3` | `y = n + 6` at `a = 0` |
| #3 | `B: L [1] 0 1^m` | `m` even (≥ 2) halts; `m` odd `↦ (3m + 7)/2 + a`; `m = 0 ↦ a + 3` | `y = m + 7` |
| #8 | `C: 1^k 0 [1] R` | `k` odd halts; `k` even `↦ 3k/2 + a + 2` | `y = k + 4` |
| #36 | `C` on the leftmost of `1^n`, right blank, `L` | `r = (n + a) mod 3`: `r = 0` halts; `r = 2`: `n ↦ n + a + 2`; `r = 1`: `N = n + a + 1`, odd halts, even `↦ 3N/2 + 4` | `y = n + 17` on `1 0 1` walls |

Examples **[P from the rules, N by run]**: #13 `z` = 5, 9, 15, 25, 39, 60,
halt (final tape `1^90`); #14 4, 8, 14, 24, 38, 59, halt; #10 `n` = 2, 6, 12,
21, 36, 57, halt; #15 6, 12, 21, halt; #3 `m` = 1, 5, 11, 21, 35, 56, halt;
#8 `k` = 2, 6, 12, 20, 32, 51, halt.

**#36 never halts from its example [P].** `C:111011011[1]` gives `n` = 1, 7,
19, 37, 61, 97, each step a true `3/2` step with `N` even, and then the left
word is used up: `A`, `B`, `C` run left writing ones for ever. Still running
at 10^6 **[N]**. #36 is the only one that tests two moduli (3, then 2), but
only one class multiplies, so it is still a valuation machine.

**All of these use fuel [P]:** every multiplication consumes one 1 of the
word on the far side, the cells written back never form a new test, and with
that word blank the machine runs away in one direction.

**Halting sets are not regular [P].** Take any of these machines and a
family where `k` fuel cells allow `k` tests, such as `D:[0]0^{z−1}1^{k+1}`
for #26: it halts iff `k > v_2(z + c)`. If `v_2(z + c) < v_2(z' + c) = k`,
the same right word `1^{k+1}` makes `z` halt and `z'` not. So no two `z`
with different valuations can share a class of a left or right automaton,
and there are infinitely many valuations.

**Why ranks exist all the same.** The decider only needs a closed regular
set that every non-halting run falls into (here: the runaway after the fuel
is gone) and a rank outside it. The number of `11` pairs ahead of the head
never grows and falls at each multiplication, which is a first level; the
search finds the rest (6 to 23 levels) for 11 of the 12. For #36 it reports
"no rank" after three closed sets. I see no obstruction there: the pairs it
lays down are `01` walls, which with `n ≡ 1 (mod 3)` are always the plain
`r = 2` case, so walls with another gap are a count that only falls **[C]**.

### #34 `---1LB_1RB0RC_0LD1LC_0LB0LA`: 4/3 with two live classes

`G(z; w) = B:[0]0^{z−1}w`, blank left. `B` fills. A `1 0^a` gives
`z + a + 2`. At a `11`, states `D`, `A`, `B` go back over the fill, erasing two
cells in three (`D` erases, `A` keeps, `B` erases) **[P]**:

- `z ≡ 1 (mod 3)`: **halt**;
- `z ≡ 0`: `G(3; (100)^{z/3} 1 w')`, that is `z ↦ 4z/3 + 3`;
- `z ≡ 2`: `G(5; (100)^{(z−2)/3} 1 w')`, that is `z ↦ (4z + 7)/3`.

With `y = z + 9`: **`y ↦ ⌊4y/3⌋`, halting when `y ≡ 1 (mod 3)`**. Both other
classes continue, and both use one 1 of `w`.

So `B:[0]0^{z−1}1^k` halts iff `k ≥ τ(z + 9) + 2`, where `τ(y)` is the number
of steps before the orbit of `y` first meets `1 mod 3` **[P]**. The example
`D:[0]1^9` is `G(2; 1^9)`: `y` = 11, 14, 18, 24, 32, 42, 56, 74, 98, 130, so
`τ = 9`, eleven ones are needed, nine are there, and **it never halts**
(`B` runs right; `1^991293` at 10^6 steps). `D:[0]1^n` halts for exactly
`n ≥ 11` among `n ≤ 64` **[N]**.

**Not regular [P].** For `r ∈ {0, 2}` the map `3q + r ↦ 4q + r` is a
bijection on `q mod 3^{k−1}`, so exactly `2^k` of the classes mod `3^k`
survive `k` steps: `τ` takes every value, and two `z` with different `τ`
are told apart by a block of ones.

**Flag.** `τ` is where the difficulty would be. Is `τ(y)` finite for every
`y ≥ 10`? The share of `y` with `τ ≥ k` is `(2/3)^k`, and the largest value
for `y ≤ 2·10^7` is 40, at `y = 737,597` (`open4x2/orbits.py`) **[N]**. I know no proof; it is the 4/3 analogue of Mahler's question about
3/2 **[C]**. It does not bear on the strict halting problem of #34: the run
ends, one way or the other, when the ones are used up, and the rank search
finds a rank (14 levels). It would decide #34 on the background `1^∞`.

## 6. Loops without fuel: #2, #4, #27, and why no rank exists

*Since decided (2026-12-25).* All three are decided in Lean
(`lean/Decidability/M4N2Free.lean`) by a certificate with a third part, a
regular set that cuts the loop and is proved by the macro rules below to
halt or enter the closed set; the rank falls outside both.
[`../certificates.md`](../certificates.md) has the construction. What follows
stands: no rank exists without that third part.

### #2 `---0LB_1RB1RC_1LA0RD_1LA1RD` and #4 `---0LB_1RB1RC_0LD0RD_1LA1RD`

`S(a; b) = B:1^a[0]0 1^b`, blank elsewhere. For #2 (`A0` halts, `A1→0LB`,
`B0→1RB`, `B1→1RC`, `C0→1LA`, `C1→0RD`, `D0→1LA`, `D1→1RD`) **[P]**:

- `B` writes two ones, passes the first 1 of the block, and `C` reads the
  next cell.
- `b ≥ 3`: `C` erases the second 1, `D` runs to the end and adds a 1 there,
  and `A`, `B`, `C` carry a hole back leftward, one cell per four steps,
  until `B` stands on the erased cell with the hole beside it. That is
  `S(a + 3; b − 2)`: **two ones traded for three**.
- `b = 2`: `D` adds its 1 at once and `A` reads the erased cell: **halt**.
- `b = 1`: `C` reads a blank, writes 1, and the hole runs left through the
  whole left block. `B` arrives on the blank beyond it: `S(0; a + 3)`.
- `b = 0`: `B` runs right for ever.

#4 differs only in `C0→0LD`, which takes two more steps per cell and gives
the same four cases **[P]**. Hence, for both,

> `S(0; n) → S(0; (3n + 3)/2)` for `n` odd, and `S(0; n)` halts for `n` even, `n ≥ 2`.

With `y = n + 3`: `y ↦ 3y/2` while `y` is even. **Every `S(0; n)`, `n ≥ 1`,
halts, after exactly `v_2(n + 3)` rounds.** Trace for both: 13, 21, 33, 51,
78, halt **[N]**; model for all `a < 40`, `b < 80` **[N]**, slowest halts
8.6·10^6 steps for #2 and 1.3·10^7 for #4. On this family the halting set is regular (`b ≥ 1`); what
is unbounded is the number of rounds. The example start `B:10100[1]` halts
at 10,974 (#2) and 16,208 (#4) steps **[N]**.

### #27 `---1LB_0RC0RB_1LD1RC_1LD1LA`

`R(m; n)` = `B` on a 1 with `m` ones to its left and `n` to its right, one
solid block. `B` erases rightward to the end, `C` adds a 1 two cells out,
`D` refills leftward, and `D`, `A`, `B` step three cells into the left part
**[P]**: `R(m; n) → R(m − 3; n + 5)`. **Three traded for five.** At the left
end, with a blank beyond:

- `m = 2`: `B` reads the blank, `C` runs to the right end, and `B` restarts
  three cells in from it: `R(n + 2; 3)`;
- `m = 1`: `A` reads the blank: **halt**;
- `m = 0`: `D` reads the blank and writes ones leftward for ever, unless
  the left word stops it.

So on `B:1^m[1]111`: `m ≡ 2 (mod 3) ↦ (5m + 5)/3` with no fuel; `m ≡ 1`
halts; `m ≡ 0` needs the left word (a `110` there gives `5m/3 + 6`: 60 → 106
and 6 → 16 **[N]**). With `u = 2m + 5`: `u ↦ 5u/3` while `3 ∣ u`, then halt
if `u ≡ 1`, and at `u ≡ 2` one fuelled step `u ↦ (5u + 26)/3`.

With blank left, `B:1^m[1]111` halts iff `2^k · u/3^k ≡ 1 (mod 3)`, `k =
v_3(u)` **[P]**; checked for `m < 400`, slowest halt 5.3·10^7 **[N]**. This
set is not ultimately periodic in `m` **[P]**: for a period `P`, write
`2P = 3^e q`; `u = 3^{e+1} t` with `t ≡ 1` and with `t ≡ 2 (mod 3)` can both
be made congruent mod `2P` to one `u' = 3^{e+2} t'`, and they differ.

**Flag.** #27 has two classes that go on, one of them free. A run is still
bounded: the free class repeats at most `v_3(u)` times, then a token is
spent. Longest orbit for odd `u ≤ 2·10^7`: 36 steps, 16 free and 20 paid
**[N]**.

### No rank of the present kind for #2, #4, #27 [P]

A rank is a tuple of levels; a level's value on a configuration is
`l(L) · W · r(R)`, where `l` and `r` are products of one natural-number
matrix per cell, chosen by the side automaton's state, and `W` by the class.

Let `c_n = B:[0]0 1^n` for #2. All `c_n`, `n ≥ 1`, halt, so none lies in a
closed set of non-halting configurations, and the run from `c_n` passes
through `c_{(3n+3)/2}` when `n` is odd. The tuple must therefore fall
strictly from `c_n` to `c_{(3n+3)/2}`.

1. The side automaton's state on `0 1^n` is ultimately periodic in `n`. So
   on each residue class of `n` beyond a threshold, each level is
   `f(n) = x · M^t · v` with `t` linear in `n`: an ℕ-rational sequence.
2. By Berstel's theorem such a sequence, split further into finitely many
   residue classes, is on each class either eventually 0 or asymptotic to
   `C · t^a · λ^t` with `C > 0`, `λ ≥ 1`. Fix one modulus `Q` for all levels.
3. Take `n_0 + 3 = 2^k` and the chain `n_i + 3 = 3^i 2^{k−i}`. Away from its
   two ends, the classes of `n_i` mod `Q` repeat with a fixed period `d`
   (multiplication by 3/2 permutes the units mod the part of `Q` prime to
   6), and every `n_i ≥ 2^k − 3`.
4. Level 1 must not rise along the chain. Around one period, from class to
   class, `log λ` drops by the factor 2/3 or more at each step (the argument
   grows by 3/2), so `λ = 1` on the cycle; then the degrees `a` cannot rise,
   so they are equal; then `C · (3/2)^a ≤ C` forces `a = 0`. So level 1 is
   eventually constant on each class of the cycle, the constants cannot rise
   round the cycle, and they are equal.
5. So for large `k` level 1 is constant on the middle of the chain. The same
   argument then applies to level 2 on those steps, and so on. No level
   falls there, yet the tuple must fall at each of about `k` steps.

For #4 the same; for #27 with `B:1^m[1]111`, `2m + 5 = 3^k`, and 5/3 for
3/2. The search agrees: "no rank" for all three, three closed sets each.

The argument uses only that the chain needs no fuel. With fuel, a level can
count the fuel, which is what the found ranks do.

## 7. What a hard machine would look like

Each multiplier here is an exchange: `p` cells of one block traded for `q`
of another per round trip (2 for 3 in #2, #4, #8; 3 for 5 in #27; 3 for 4 in
#34; 2 for 4 in #6, #21; 3 for 6 in #32), and what is left when the block is
not a multiple of `p` selects the next action. A Collatz-type problem needs
two leftovers that both restart the exchange from the tape alone. In this
list a leftover does one of three things: halt, restart free (one class at
most: #2, #4, #27), or restart after reading a fresh cell. With one class
restarting free, the block is `y ↦ (q/p) y` on multiples of `p` and the
loop length is a valuation.

The free-loop probe (section 1) saw no other free multiplication on unary
and period-2 tapes **[N]**. It did not try longer periods.

## 8. Limits of this report

- Macro rules are proved for one canonical family per machine, with the far
  side blank or a plain fuel word. Full halting sets, with arbitrary words
  on both sides, were not derived for any machine.
- "Regular?" is answered on those families. Non-regular there implies
  non-regular; regular there says nothing about the whole set (#2, #4).
- The integer multipliers and 17 of the 18 counters are classified from one
  or two traces each, not from a derivation, except where marked **[P]**.
- Section 6's impossibility is for ranks as `Rank.lean` defines them, and
  relies on Berstel's theorem as cited, not reproved.
- The rank probe is one run at 150 s with the search's default bounds. "No
  rank" there is not a proof for the seven machines outside section 6.
- The 49 are the machines a span-10 search left open. Nothing here speaks to
  (4,2) machines outside the list.

## 9. All 49

Group and multiplier are the classification above; the run and the probe
are regenerated by `open4x2/table.py`.

| # | Machine | Example start | Run of the example | Group | Rank probe |
|---|---|---|---|---|---|
| 1 | `0LB0RC_1LA---_1RD0RD_0RA1RB` | `C:1011111[0]` | halts at 4296 | integer x2 | none found, 3 closed sets tried |
| 2 | `---0LB_1RB1RC_1LA0RD_1LA1RD` | `B:10100[1]` | halts at 10974 | rational 3/2, free | none found, 3 closed sets tried |
| 3 | `0LB---_0RC0RD_1LA0RC_0RB1RC` | `B:1110111[0]` | halts at 5292 | rational 3/2 | found, 10 levels |
| 4 | `---0LB_1RB1RC_0LD0RD_1LA1RD` | `B:10100[1]` | halts at 16208 | rational 3/2, free | none found, 3 closed sets tried |
| 5 | `---0LB_1LC0LC_0LD0LA_1RD1RB` | `B:[0]10100101` | halts at 4024 | integer x3 | timeout at 150 s |
| 6 | `---0LB_0RC1LC_0LD0LC_1RB0LA` | `D:[0]1111101` | halts at 5981 | integer x2 | timeout at 150 s |
| 7 | `---0LB_0LC1LA_1LD0LD_1RD1RB` | `A:[1]0111111` | halts at 5415 | rational 3/2 | found, 11 levels |
| 8 | `---1LB_0RC0LB_0LD0LC_1RB0LA` | `A:[1]101011101` | halts at 4650 | rational 3/2 | found, 23 levels |
| 9 | `0LB---_1RC0LA_0RB1LD_1RB0LD` | `A:[0]10101011` | halts at 4200 | counter | found, 8 levels |
| 10 | `1LA1LB_1LC0RB_1RD---_1LA0RD` | `C:11101111[0]` | halts at 4609 | rational 3/2 | found, 6 levels |
| 11 | `0LB0LA_1RC1LB_1RD0LA_1RB---` | `D:[0]100100101` | halts at 4020 | integer x3 | none found, 3 closed sets tried |
| 12 | `0LB0LA_1RB1RC_1RD0LC_1LA---` | `C:[1]111101` | halts at 5319 | integer x2 | found, 11 levels |
| 13 | `0LB0LA_1RC1LB_1RD1RC_1RA---` | `A:[1]001110111` | halts at 4634 | rational 3/2 | found, 6 levels |
| 14 | `0LB---_1RC1LB_1RD1RC_1RA0LD` | `A:[0]11110111` | halts at 4609 | rational 3/2 | found, 10 levels |
| 15 | `1LA1LB_1LC---_1RD0RC_1LA0RD` | `B:111011101[0]` | halts at 4636 | rational 3/2 | found, 8 levels |
| 16 | `---0LB_0LC0RD_1LD1LB_1RB0RA` | `A:[1]11111111` | halts at 7632 | integer x4 | found, 29 levels |
| 17 | `---1LB_0LC1RD_1LD0LB_0RB0RA` | `C:[1]11111111` | halts at 5330 | integer x2 | found, 14 levels |
| 18 | `---0LB_0RC1LD_1LB1RC_1LC1LA` | `C:[0]000000001` | halts at 4056 | counter | timeout at 150 s |
| 19 | `---0LB_1RC1LB_1RA1RD_0LB0RC` | `B:[1]011111111` | halts at 4083 | counter | found, 5 levels |
| 20 | `0LB0LA_1RB1RC_1RD---_1LA0LD` | `D:[1]111101` | halts at 5457 | integer x2 | found, 12 levels |
| 21 | `---1LB_0LC0LB_1RD0LD_0RB0LA` | `A:[1]111101` | halts at 5721 | integer x2 | found, 16 levels |
| 22 | `---1LB_1RC0RA_0RB1LD_1RB0LD` | `A:[1]11111111` | halts at 4102 | counter | found, 8 levels |
| 23 | `---0LB_0LC1LA_0LD0RB_1RD1RB` | `A:[1]100111111` | halts at 8623 | rational 3/2 | found, 9 levels |
| 24 | `---1LB_1RC0LB_1RD1RA_0RC1LC` | `D:[1]11111111` | halts at 5094 | counter | found, 5 levels |
| 25 | `---1LB_1RC0LB_1RD1RA_0RC1LB` | `C:[0]111111111` | halts at 4085 | counter | found, 6 levels |
| 26 | `---0LB_0LC1LA_0LD0LD_1RD1RB` | `A:[1]100111111` | halts at 5855 | rational 3/2 | found, 7 levels |
| 27 | `---1LB_0RC0RB_1LD1RC_1LD1LA` | `B:110110110[1]` | halts at 10693 | rational 5/3, free | none found, 3 closed sets tried |
| 28 | `---0LB_0LC1LA_1RB0LD_1RD1RB` | `C:[0]100111111` | halts at 5867 | rational 3/2 | found, 9 levels |
| 29 | `---0LB_1RA1RC_0LD0RB_1RB1LD` | `B:[1]011111111` | halts at 4101 | counter | found, 5 levels |
| 30 | `---0LB_0LC1LB_1RD0LC_1RC1RA` | `B:[1]101111111` | halts at 5275 | integer x2 | found, 12 levels |
| 31 | `0LB0LA_1RB0RC_1RD0LC_1LA---` | `B:1010000[1]` | halts at 6034 | integer x3 | found, 18 levels |
| 32 | `---1LB_0RC0RB_0RD1RC_1LD1LA` | `B:110110011[1]` | halts at 6339 | integer x2 | none found, 3 closed sets tried |
| 33 | `---1LB_0RC0LB_1RD1RC_1LA0LD` | `B:1010101[0]1` | halts at 5420 | counter | found, 18 levels |
| 34 | `---1LB_1RB0RC_0LD1LC_0LB0LA` | `D:[0]111111111` | running at 10^6 | rational 4/3 | found, 14 levels |
| 35 | `---0LB_0LC1LA_0LD0LC_1RD1RB` | `A:[1]111110011` | halts at 5705 | integer x2 | found, 8 levels |
| 36 | `1LB---_1LC1RD_1LA0RC_1RB0RB` | `C:111011011[1]` | running at 10^6 | rational 3/2 | none found, 3 closed sets tried |
| 37 | `---1LB_0LC0LA_1RC0RD_0LB1LD` | `A:[1]100111111` | halts at 6137 | rational 3/2 | found, 9 levels |
| 38 | `---0LB_1RC1LB_0LB1RD_1RA0RC` | `C:[0]111111111` | halts at 6113 | counter | found, 6 levels |
| 39 | `---0LB_1RC1LB_0LB1RD_0RA0RC` | `C:[0]111111111` | halts at 6131 | counter | found, 6 levels |
| 40 | `---0LB_1RC1LB_1LD1RD_1RA0RC` | `C:[0]111111111` | halts at 6113 | counter | found, 7 levels |
| 41 | `---0LB_1RA0RC_0LD1RB_1RC1LD` | `C:[0]111111111` | halts at 6149 | counter | found, 6 levels |
| 42 | `---0LB_1RC1LA_1RD1RC_1LB1LD` | `D:[1]001001001` | halts at 5110 | integer x2 | none found, 1 closed set tried |
| 43 | `---1LB_0RC0RA_1RB1LD_1RC0LD` | `A:[1]111111111` | halts at 6151 | counter | found, 6 levels |
| 44 | `---1LB_1RC0LB_1RD1LB_0RC0RA` | `A:[1]111111111` | halts at 6131 | counter | found, 7 levels |
| 45 | `---1LB_1RC0LB_1RD1LB_0RC1RA` | `A:[1]111111111` | halts at 6113 | counter | found, 7 levels |
| 46 | `---1LB_1RC0LA_1RD1RC_1LB1LD` | `D:[1]001001001` | halts at 5214 | integer x2 | none found, 1 closed set tried |
| 47 | `0LB---_1RA1RC_0LD0RB_1RB1LD` | `A:[0]000000001` | halts at 4104 | counter | found, 6 levels |
| 48 | `---1LB_1LA0RC_0LD1RB_1RC1LD` | `C:[0]000000001` | halts at 6290 | counter | none found, 3 closed sets tried |
| 49 | `0LB1RC_1LA0LD_1LB0RC_1RB---` | `D:100000000[0]` | halts at 4102 | counter | found, 10 levels |

## 10. Files and commands

All in [`../open4x2/`](../open4x2/); paths are relative to each script, and
the two C programs are compiled on first use.

| File | Use |
|---|---|
| `sim.c` | `sim SPEC CONFIG MAXSTEPS [MODE] [LIMIT]`: one run; mode 1 prints at each turn |
| `phases.sh` | `phases.sh SPEC CONFIG STEPS REGEX`: the turns matching a pattern, run-length coded |
| `brute.c`, `harness.py` | batch runner and configuration helpers |
| `family.py` | `family.py SPEC 'D:[0](0){u}1(1){v}' -u 0:40 -v 0:14`: halting grid of a two-parameter family |
| `macro.py` | the macro rules as models, checked against the machines (about a minute) |
| `unary.py` | `unary.py all`: the free-loop probe (30 s) |
| `orbits.py` | stopping times of the two-branch maps of #34 and #27 |
| `rankprobe.py`, `rankprobe.tsv` | `utmost rank` on the 49 and its results |
| `table.py` | the table of section 9 |
| `tm.py` | `tm.py SPEC…`: transition tables in readable form |
