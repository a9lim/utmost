# (4, 2): the "few visits" tier, second batch (few2 lane, 2026-12-29)

Targets from the narrow survey (`4x2-narrow.md`, `../data/4x2-narrow-exempt.tsv`), by rank:

- #8 `---1LB_1LC0RD_1LA0LC_1RD1RB` (AT), narrowest `B:.*1[0]`
- #13 `---1LB_1LC1RD_1LD0LB_1LA0RB` (AT), narrowest `D:.*10101[0]`
- #14 `1LA0RB_1LC1RA_0LD---_0LA0LC` (AT), four patterns
- #15 `---0LB_0LC1LC_1RD0LA_1RC0RD` (AT), five patterns
- #16 `0LA0LB_1RB0RC_0RD---_1LA1RA` (T), `C:.*0[0] B:[0].*`

Modules under `lean/Decidability/M4N2/Few2/`, batch root `lean/Few2Batch.lean`, rows in
`../data/4x2-few2-proved.tsv`. First try on each: run-length side automata
(`../docket4x2/runsides.py`), as the easy lane closed #3 and #6 (`4x2-easy.md` §4-5).

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Where it stands

#16 and #15 are decided in `Few2Batch` by bounds on nested scans
(§§16–17). Their rows are in `../data/4x2-few2-proved.tsv`.

- #8 and #13 have Lean reductions to word iterations (§§18–20).
  There are examples with nine and seven restarts respectively.
- #14 has a second translated cycle and shares a Lean reduction with T20 and T19
  ([`4x2-gliders2.md`](4x2-gliders2.md) §18).
- #15 is reduced to `C:[0]100.*` (§9), then closed by scanning to the left (§17).
- #16 had at most five visits in the survey (§3) and a six-case walk (§8).
  The proof works directly on all finite inputs without a bound on visits.

## Collatz watch

Nothing seen: all five are passes, bouncers and zigzags.

## Log

### 1. Run-length sides, first grid [ran]

`runsides.py` over evtc's closed set, nothing exempt, one thread, 30 s a try (fresh
`target/release/utmost`; every try either finished its search or timed out, none refused).
Side specs `0=K.P,1=K.P` (runs of each symbol exact up to K, then mod P, nearest run only).

- #8: all 25 pairs of `{0=3.2,1=0.1; 0=1.1,1=3.2; 0=3.2,1=3.2; 0=4.2,1=1.1; 0=1.1,1=4.2}`
  finish with 16 to 84 class transitions left (3 time out). Best `L 0=3.2,1=0.1, R
  0=3.2,1=0.1`, 16 left: all of them `D` reading a 1 and stepping right into `B` before a 0-run
  or the blank (`D:1[1]0^k`, `D:10[1]0^k`, k = 0..6) plus `A:1[1]1 -> B`. So what's missing is
  exactly the right pass reaching a 0-run and turning, the frontier visit among them.
- #13 (9 pairs of the first three specs): 6 to 31 left; best `L 0=1.1,1=3.2, R 0=3.2,1=0.1`,
  6 left in 7 s (4 levels).
- #14: all 9 time out at 30 s (evtc's set has 29 patterns).
- #15: 16 to 37 left; best `L 0=3.2,1=0.1, R 0=1.1,1=3.2`, 16.
- #16: 49 to 142 left; best `L 0=1.1,1=3.2, R 0=1.1,1=3.2`, 49.

### 2. Bigger side automata, LP finish: no help [ran, dead]

- Side automata that remember the last R runs (each by its own K.P class) times a window of
  W cells, or an alternating-stretch length (`rs2.py` in the lane's scratchpad), on #13 and #8:
  every larger automaton left *more* transitions (#13: 14 to 19 against 6; #8: 60 to 304
  against 16). The sweep's level search is greedy, and larger side automata make it worse,
  not better.
- `lplevels.py` over #13's 6-left partial with features `ones`, `ones,moments`,
  `ones,pairs`, `ones,marks`: 8 left each time.

### 3. Visits over every word (C, `vis.c` in the scratchpad) [ran]

Returns to the narrow pattern from it, over all free words of L cells after the context:

| # | pattern | L = 12 | 16 | 20 | 22 |
|---|---|---|---|---|---|
| 8 | `B:.*1[0]` | 3 | 5 | 7 | 7 |
| 13 | `D:.*10101[0]` | 3 | 5 | 5 | |
| 14 | `B:.*010[0]` (cyclers aside) | 2 | 3 | 4 | |
| 16 | `C:.*0[0]` and `B:[0].*` from `C:.*0[0]` | 5 | 5 | 5 | |
| 16 | the same from `B:[0].*` (mirrored) | 5 | 5 | 5 | 5 |

#8's visits grow about one per two cells (they come in pairs: `1^a 0 1 1 u -> 1^(a+1) 0 1 0 u`
is a visit 9 + 2a steps later that reads nothing new), so #8 needs a measure. #16's total stays
at 5 (halting runs at most 3 from the right, 4 from the left at 22 cells), which makes it the
N2-shaped target: a fixed number of rounds. #15's right visit map is only the trivial pass
`B:.*1[0]`: `1 1 0 u -> u` in 3 steps (B keeps a cell, C and A erase two 1s); every other
case settles without coming back to `B:.*1[0]`.

### 4. #15: with run-length sides the right frontier needs no exemption [ran]

`runsides.py --L 0=3.2,1=0.1 --R 0=1.1,1=3.2 --exempt 'C:[0]100.*' -- ---0LB_0LC1LC_1RD0LA_1RC0RD`
ranks: 7 levels, 0.11 s. Over evtc's sides `C:[0]100.*` alone leaves 4 transitions, and
`B:.*1[0]` alone leaves 16 under either. So for #15, `hE` is the left frontier only: `C` on a
blank at the left end with `1 0 0 r` to its right. Narrower left patterns under the same sides
(`C:[0]1000.*`, `C:[0]1001.*`, `C:[0]10000.*`, `C:[0]10001.*`, `C:[0]10010.*`,
`C:[0]10011.*`) each leave 10 to 17.

**#15 read through `C` [hand, ran].** Every move of #15 passes through `C`, and two macro
moves cover all of it (checked against the machine on 20,000 random configurations,
`val15.py`). In tape order, head in brackets:

- `R_a`: `[0] 1^a 0 y` -> `1 0^a 1 [y]` (`C0`, then `D` erases the run of 1s and writes a 1
  at the 0 after it); if everything after the run is blank, the closed `C:.*[0]`/`D:.*[0]`.
- `L`: `w z 1 [1]` -> `[w] z 0 0` (`C1`, `A1`, `B` keeps `z`); `0 [1]` and a blank there halt.

From the left frontier `C:[0]100.*` the walk is `R_1` to `1 0 1 [0] r`, then R-moves run
right into `r` and L-moves come back in steps of 3. A bouncer appears in 0-seas: `[0] 0 0 0 1
0^k` takes `R_0 R_0 L L` to move two cells left with `k` two larger (12 machine steps), and at
the left end it is the closed `C:[0]0001.*`. Returns to `C:[0]100.*` from it: at most 2 over
every word of 20 cells; the commonest is `100 0001101010 u -> 100 1001001001000 u` (24-33
steps, the frontier three cells left).

### 5. Run sides and single frontiers on #8, #13, #16 [ran]

`exgrid.py` (scratch) tried each frontier of the narrowest exemption alone, and narrower ones,
under five run-length side pairs, 40 s each:

- #8: `B:.*1[0]` ranks under `--L 0=3.2,1=0.1 --R 0=3.2,1=0.1` (5 levels), the same exemption
  evtc's sides need; `B:.*11[0]` and `B:.*01[0]` don't.
- #13: `D:.*1[0]` and `D:.*101[0]` rank (8 levels), but those are wider than evtc's
  `D:.*10101[0]`; `D:.*0101[0]` and `D:.*10101[0]` don't rank under run sides.
- #16: neither `C:.*0[0]` nor `B:[0].*` alone ranks (44 to 134 transitions left), nor both.
- #15: a grid of 8 x 8 run-length side pairs (20 s each) on `C:[0]1001.*` and `C:[0]1000.*`
  alone: none ranks (10 left at best, `ex15.txt` in scratch).

So run sides narrow nothing except #15's right frontier (§4).

### 6. A finite-state count (`Utmost/Descent.lean`) on #15 and #16 [ran, dead so far]

#15 and #16 come back to their frontiers a bounded number of times (§3, and below), which is
the case `Utmost/Descent.lean` was written for (the (2, 3) `ZigzagOne`): side automata `B`,
a class function `g` that never rises and falls at every marked class, and the rank with
exempt classes. `decidability/docket4x2/few2/desc2.c` is a (4, 2) version of the 2x3
`frontier.c`: it takes any pair of side automata (tables from `gen.py`: windows of `J` cells
with a far-1 flag, the last `R` runs with lengths exact below `K` then mod `P`, or a `P`-cell
prefix from the far end plus a `J`-cell window), builds the class graph Descent checks, and
looks for a cycle through a marked class (Tarjan; `g` = most marked classes on a path when
there is none). It prints one such cycle.

Every automaton tried has such a cycle, for both machines: windows `J = 3..8`, runs
`R = 2..4, K = 2..3, P = 1..2` (15 to 853 states a side), prefix+window `P, J` from `2, 4`
to `5, 6` (96 to 3072 states). The cycles show what is lost, and it is the same thing each
time: when the head pops cells off a half-tape whose far part the automaton has forgotten
(a gap, or runs beyond the `R` it keeps), the preimage may drop or add cells there, and both
machines depend on exact lengths (#15's `R_0` crosses 0-runs two cells at a time, #16's fills
run to the next 1 however far). For #16 the cycle is a fill from the left end over a long run
of blanks, a chain of `1 [1] 1 1 -> 0 0 1 [1]` moves to the right end, and a sweep back to a
left end the automaton has reconstructed one cell too short. A count may still exist over
automata built for the machine, as the 2x3 one was; none of these generic families gives one.

### 7. #15: one return at most [ran]

`few2/e15.c`, all `r` of 18 cells after `C:[0]100`, up to 200,000 steps: every run halts or
leaves for the closed set (the bouncer or cycler, over 3,900 cells out) with **at most one
return** to `C:[0]100.*`: 0 returns in 261,249 runs, 1 in 888. Returns come mostly from
`r = 000…` (806) and a few from `100…`, `110…`, `001…`. `few2/e15r.c` lists them: the return
lands at the cell 1 or 3 left of the old frontier, and the word it brings back is
`(100)^k` then the untouched rest, e.g. `100 0001101010 u -> 100 1001001001000 u`. From
`C:[0](100)^k u` the walk is `k` moves `R_1` to `(101)^k [0] u`.

**Where a return can come from [hand].** The walk reaches a left end only by `L`, which reads
`h-1` (has to be 1) and `h-2 = z` and lands on `h-3`. With the support's leftmost cell at `l`:
landing on `l-1` needs `1 1 [1]` at `l..l+2` and gives `C:[0]100` (a return); landing on
`l-2` needs `1 [1]` at `l, l+1` and gives `C:[0]000`; further out it halts. After the first
`R_1` the left end is `1 0 1`, and from there a landing on `l+2` or on `l` halts, and one on
`l+1` (with `z = 1`) gives `1 1 0 1`. So a return takes several landings at the left end in
the right order; the cells involved are few, but what each landing finds depends on what the
walk did to the right, which is where a hand proof would have to say something about every
`r`.

### 8. #16: the walk through `A` on a 1 [ran, hand]

`few2/aw16.py` (checked against the machine on 30,000 random configurations, `valaw16.py`, 0
mismatches): from `A` on a 1 at `p`, the next `A`-on-a-1 or end, in tape order:

- `p-1 = 1`, two 1s: both are erased and `D` looks at `p+1`: `X 1 0^j 1 [1] 0 -> X [1] 0^(j+2) 1`
  (`A` sweeps left to the next 1, or `A:[0].*` closed if there is none);
  `1 [1] 1 0 -> 0 0 [1] 0`; `1 [1] 1 1 -> 0 0 1 [1]`.
- `p-1 = 0`, a lone 1: `B` fills the 0s to the right with 1s up to the next 1 at `s`, erases
  it, and `C` reads `s+1`: `0 [1] 0^k 1 0 0 -> 1^(k+1) [1] 0 0 1`, `0 [1] 0^k 1 0 1 0 ->
  1^(k+2) 0 0 [1] 0`, `0 [1] 0^k 1 0 1 1 -> 1^(k+2) 0 0 1 [1]`, `0 [1] 0^k 1 1` halts, and no 1
  to the right is `B:.*[0]` closed.

The frontiers are the two ends of this: `C:.*0[0]` is the fill erasing the rightmost 1 with
blanks after it, `B:[0].*` the lone-1 case at the leftmost 1. Visit chains (`vm16.py`,
`ch16.py` in scratch) turn arbitrary words into very regular ones after one or two visits,
right-frontier words `1^a (0 1^3)^i ...` and left-frontier words `0001 (01)^i ...`, e.g.
`R:111110011111100 -> L:00010100010101001 -> R:11110111111111000 -> R:1111111101110111110
-> R:111111110111111101110 -> B:.*[0]`. Five visits is the most seen (§3). A proof in the
N2 style would be a first pass over an arbitrary word and then a fixed number of passes
over those regular words.

### 9. #15 in Lean: the reduction [lean]

`lean/Decidability/M4N2/Few2/F15.lean`, root `lean/Few2Batch.lean`, `lean_lib Few2Batch`.
The run-side rank of §4 (`runsides.py --L 0=3.2,1=0.1 --R 0=1.1,1=3.2 --exempt 'C:[0]100.*'
--lean`, 11 x 12 side states, seven levels) unchanged, and the exempt class turned into a
plain hypothesis:

```lean
def FrontierSettles : Prop :=
  ∀ r : List (Fin 2), Settles (.running sC ⟨[], O, I :: O :: O :: r⟩)
theorem decided_of_frontier (hF : FrontierSettles) : MachineDecidedBy machine (...)
```

The class bookkeeping is short because the right automaton's state is odd exactly after a
1 and state 1 is "a 1 after two blanks" (`dR_one`, `dR_far`, `dR_even`, all `decide
+kernel`). `code_eq : machine.code = 53532600`. `lake build Few2Batch` under the heavy-build
lock: 17 jobs, F15 3.3 s, 1.3 GB peak; axioms `[propext, Quot.sound]`.

What is missing is `FrontierSettles`. The rank cannot be reused inside it: from a frontier
configuration the run reaches settled or *some* frontier configuration, and the proof needs
to know which (§7: at most one return, landing on `C:[0](100)^k u`), which takes a statement
about the walk over every `r`.

### 10. #8 and #13 visit maps [ran]

`vmap.py` (scratch), 10 and 9 free cells. #8 (`B:.*1[0]`): `1^a 0 1 1 -> 1^(a+1) 0 1 0`
(9 + 2a steps, 248 of 266 visits), then `1^a 0 1 0 0 1 1 1 1 -> 1^a 0 1 1 0 1 0 0 1 0`,
`1 0 1 0 0 1 0 0 1 1 -> 1 1 0 1 0 1 0 1 0 1 0` and a few more, each one a left pass over
`1^a 0 1 0` blocks with one or more turns. #13 (`D:.*10101[0]`): `10101 1 -> 10101 0 0`
(21 steps, 128 of 189), and the rest collapse to `(10)^k 100…` shapes after 29 to 65
steps. Both grow by one visit per one or two cells read, as §3 found.

## Second lane (few2b, 2026-12-29): #15's frontier, then #16

Tools in `../docket4x2/few2b/` (`walk.py` the C-walk of §4, `wout.py` the walk on a word
with exits, `e15k.c`/`e15m.c` runs from `C:[0](100)^K x`, `absreach.py` abstract reachability
over side automata).

### 11. #15 as a walk with exits [hand, ran]

Write `Walk(w)` for the C-walk with the head on the first cell of `w` and nothing assumed
to its left, run until the head first leaves `w` to the left. It ends in one of five ways:
it halts or settles inside (`D:.*[0]`, the cycler to the right), or it exits

- `E1`: an L move from cell 2 lands on cell -1 (cells 1, 2 erased, cell 0 kept);
- `E2`: an L move from cell 1 lands on cell -2 (cells 0, 1 erased, cell -1 untouched);
- `E3`: an L move from cell 0, which reads cell -1 (halts there if it is blank).

Then the whole run from the left end is `LeftEnd(u)` = `Walk(u)` with blanks to the left:
`E3` halts; `E2` gives `LeftEnd(0000 u'[2:])`; `E1` gives `LeftEnd(0000 u'[3:])` if
`u'[0] = 0` and the frontier `C:[0]100 u'[3:]` if `u'[0] = 1`. The frontier itself is
`LeftEnd(0100 r)`. Over every `w = 0 v`, `v` up to 14 cells, an `E1` exit always has
`u'[0] = 1` [ran], so at the left end every `E1` is a return and every `E2` a new
`LeftEnd` on `0000 …` (the left-end bouncer `C:[0]0001.*` is that loop).

**What an exit leaves [ran].** Over the same words, the part of `w` the walk read is
rewritten into 3-cell blocks `z00` (`z` = 0 or 1), aligned at the cell after the landing,
then at most two blanks, then the untouched rest: an exit is one long L-sweep (each L move
erases two cells and keeps the third), and it sweeps the whole read region.

**The left end in the first round [hand].** After `R_1` the tape is `1 0 1 [0] r`. With
`1^j 0 1` at the left end and the head after it, a sub-walk exiting `E1` halts, `E2` makes
it `1^(j+1) 0 1`, and `E3` sweeps `1^j` in steps of 3: `j ≡ 0 (mod 3)` returns to the
frontier, `j ≡ 1` halts, `j ≡ 2` lands two cells left (an `E2` of the whole walk). So the
frontier's own walk exits `E1` exactly when `j` reaches a multiple of 3.

### 12. #15: from `C:[0](100)^K x` with K ≥ 3 there is no return [ran]

`e15k.c`, all `x` of 16 cells, 200,000 steps: from `C:[0](100)^K x` (the walk makes it
`(101)^K [0] x` in K moves) the number of runs that return is 201 for K = 1 (this is the
frontier itself), 62 for K = 2, and **0 for K = 3, 4, 5, 6**, and the halting and settling
counts are the same for every K ≥ 3. `e15m.c`: the head goes at most 8 cells left of where
the blocks end, except in the sweep that crosses every block and halts on the first. In the
frontier's terms: each time a sub-walk exits `E3` with the run before it of length ≡ 0 mod
3, one block's `0` is overwritten (the block is "consumed"), and over these words at most
two are. The returns themselves (all 888 of `r` up to 18 cells, §7) land on
`C:[0](100)^k u` with `k ≥ 5`, or on `C:[0]100 000 …`; from every one of them the next walk
ends in a halt, the cycler or `E3` without a second `LeftEnd` [ran, 15 cells].

### 13. Invariants by abstract reachability: spurious [ran, dead]

The plan was an invariant for the second round: a regular set of configurations closed
under the step (halting allowed), containing `(101)^K [0] x` for every `x` and missing the
frontier class, which with the rank gives "settles". `absreach.py` computes the forward
closure over side automata (exact first 9-12 cells from the far left end × run-length
classes; right: run-length × a 3-cell window). Every choice reaches the frontier class,
along paths that do not concretize: the automaton cannot tell how many cells lie between
its exact prefix and the head, so a pop can drop the head straight into the prefix. The
walk depends on exact run lengths everywhere (§6), and a generic far-end tracker loses
them.

### 14. #15: return chains are two deep, and why the second round's no-return is not local [ran, hand, dead]

**Return chains [ran].** `few2b/pbfs.c`, `pbfs.py`: from `C:[0]100 P x` over every `x` of
16 cells, collect the part of the first return word the walk has read, then repeat from
each such prefix. From arbitrary `r` the read prefixes are 10 words, all 3-cell blocks over
`100`/`000` of 12 to 18 cells (`(100)^4`, `(100)^4 000`, `000 (100)^4`, `0^15`, ...). From
those, 20 prefixes, all `(100)^8 …` or longer. From those, nothing: no third return. Of the
first ten only `0^15` (and `0^18`, `0^21`, in longer runs) return again, always on to
`(100)^{≥8}` (`chainret.c`). Random `x` up to 80 cells after `(100)^3` never return
(`rndk.c`, 900,000 runs). Most returns seen in any run: 2.

**The wall calculus [hand].** In the second round the blocks the walk has passed form a
wall `(101)^k` and everything to its right is junk the walk is processing. The head can
first come below the wall's boundary `β` only by an L move from `β`, `β+1` or `β+2`
(E3, E2, E1 relative to the wall), with the wall untouched until then. Against `(101)^k`:
E1 halts, E3 sweeps the whole wall and halts on its first cell, E2 turns the last block into
`1101` (`(101)^(k-1) 1^j 0 1` with `j = 1`) and goes back into the junk. Against
`(101)^(k-1) 1^j 0 1`: E1 halts, E2 makes `j+1`, E3 sweeps `1^j` by threes: `j ≡ 0`
halts on the block's last `1`, `j ≡ 1` sweeps the rest of the wall and halts, `j ≡ 2`
consumes a block, `(101)^(k-2) 110 (110)^((j-2)/3) 11111`, and the tails multiply from
there.

**The junk decides, not the wall [ran, dead].** `few2b/pds15.py`: a pushdown abstraction
with the left half-tape exact (post* by saturation, Schwoon's algorithm, left stack read
from the head out, blanks as the bottom) and the right half-tape cut to a window of `W`
cells, farther cells adversarial. From the successor of `C:[0]100 (100)^3 …` it reaches
the frontier class for every `W` tried (4 to 16; 12.7M transitions at 16, 20 s), with right
sides that are all `2^(W/3)` block words `(100|000)^(W/3)`. The real machine never returns
from there, so the no-return fact depends on what the junk holds after each sweep (`z00`
blocks whose `z`s are kept cells of the junk, §11), not only on the wall: an adversary who
may choose the junk's exits E1/E2/E3 freely does consume the wall to the left end. A
regular invariant that is exact on one side and windowed on the other is too coarse, and
the same goes for any proof that treats the junk's exits as free.

So a proof of `FrontierSettles` has to follow the junk: what the walk on `x` leaves (§11's
`z00` blocks), what the walk does on those blocks when it comes back (`Walk(0000 B rest)`
in the summary of §11), and the wall at the same time. It would be a three-round hand proof
(arbitrary `r`, then the block words of the first return, then `(100)^{≥8}`) with the
walk, its exits and the block walk as lemmas, larger than N2 by a good margin. Not started
in Lean.

### 15. #16 in Lean: the reduction to its two frontiers [lean], and the visits [ran, dead]

`lean/Decidability/M4N2/Few2/F16.lean`, in `Few2Batch`. evtc's closed set (`A:[0].*`,
`B:.*[0]`, 3 × 2 side states) and `utmost rank --sweep --exempt 'C:.*0[0]' --exempt
'B:[0].*'` (8 levels, 0.2 s), both as emitted; the four exempt classes are exactly the two
frontiers (`machineExempt_spec`, `decide +kernel`), so the theorem is

```lean
def RightSettles : Prop := ∀ l, Settles (.running sC ⟨O :: l, O, []⟩)
def LeftSettles : Prop := ∀ r, Settles (.running sB ⟨[], O, r⟩)
theorem decided_of_frontiers (hR : RightSettles) (hL : LeftSettles) : MachineDecidedBy machine (...)
```

`code_eq : machine.code = 479115926`. `lake build Few2Batch` under the heavy-build lock:
F16 0.4 s, axioms `[propext, Quot.sound]`.

**Visits [ran].** `few2b/vis16.c`, every word of 14 cells: from the right frontier
`0:4432 1:5175 2:5873 3:774 4:120 5:10`, from the left `0:11967 1:3824 2:384 3:159 4:49
5:1` (visits after the start). Every run with four or more ends moving off to one side (the
closed set). After one visit the words are the regular ones of §8 (`R:0111 0111 …`,
`L:0001 (01)^i …`).

**A pushdown abstraction has the cycle the machine doesn't [ran, dead].** Mirrored, with
the original right half-tape exact (the processed side; post* as in §14) and the original
left cut to a window: with a plain window (8 cells) a right-frontier word `0^8 …` reaches
itself, since a long 0-run pushes everything past the window. With a window of up to 4
runs, lengths 1, 2, ≥3, the last a lower bound (`few2b/pdsr.py`, `r16g.py`), the
right-frontier windows reachable from an arbitrary word are exactly 8, all `0 1^{≥3} …` or
`0^{≥3} 1^{≥3} …`, the real shapes; but from each of the 8 the same 7 or 8 are reachable
again. So, as on #15, the bound on visits is not carried by a window on the unprocessed
side: it is the processed region's length against the counter that the passes increment
(growth-induction §3 reads this side as a binary counter, visits adding small constants,
a frontier visit a carry off the far end).

### 16. #16 decided by counting even gaps [lean, 2026-12-31]

For `0LA0LB_1RB0RC_0RD---_1LA1RA` use the reduction of §15. The
proof is under [`Few2/F16/`](../../lean/Decidability/M4N2/Few2/F16/).
The scan setup and the argument from total scans to both frontiers
are shared with #30 in [`GapScan/`](../../lean/Decidability/M4N2/GapScan/).

**A scan.** Encode the right word as a list of gaps. Each entry
`k` means `0^k 1`. Omit trailing blanks. Let `p` denote a gap of
one, the word `01`. Write `G(w) = x` when B on a 1 with right word
`w` returns to the preceding cell in A with right word a blank
followed by `x`. The rest of the left tape is arbitrary. A scan can
also halt or enter the closed set, ending all enclosing calls.
Commas below separate gaps, with `w` standing for an arbitrary tail.

    G(empty)         = p
    G(0,w)           = done
    G(k+2,w)         = 1,k,w
    G(1)             = done
    G(1,0)           = 3
    G(1,0,0,w)       = add2(G(1,w))
    G(1,0,k+1,w)     = 3,k,w
    G(1,2j+2,w)      = 2,p^(j+1),G(w)
    G(1,2j+1,w)      = 1,1,G(p^j,G(w))

Here `add2` increases the first gap by two. Every live result
starts with a positive gap. The last two rules come from crossing
the string of 1s that B writes on the way out. Each pair of 1s
prepends a unit gap on the way back. In the last rule the unpaired
1 causes a second scan.

**Why two calls fit.** Let `n` count even gaps (including 0), and
`s` be the length in cells. Call a word protected if the last even
gap is 0 followed only by unit gaps, or 2 followed by a nonempty
string of unit gaps. With no even gap require a nonempty string of
units. A protected word stays protected when units are added in front.

Induct on `(n,s)` for termination and the following simultaneous
bound. The even count never increases. At equal count the scan adds
at most two cells. If it adds any, its output is protected. If its
input is protected, its output is protected and it cannot add cells.

- In `1,0,k+1,w` the count drops by two if `k` is odd. At equal count
  the even gap moves one place to the right. When the 0 was the last
  even gap of a protected word, `k+1` was a unit, so the new gap
  is again 0.
- In `1,2j+2,w` growth in the inner call leaves exactly the suffix
  needed to put a 2 and `j+1` units in front.
- In `1,2j+1,w` the second argument at equal count has at most
  `s(w) + 2 + 2j` cells, two fewer than the input. If the first
  call grew, the second has a protected input. Otherwise the second
  has the full allowance of two. When `w` is empty the second call
  on a nonempty string of units settles.

**Both frontiers.** The right frontier enters an A return in four
steps. At the left frontier we can run the scan on the first 1 after
the initial blanks. For any return, reading one more left symbol
gives another return or settles. With only blanks left, A is in the
closed set. B can give one more B return with a leading unit gap,
which goes to A or settles. This proves `right` and `left` for
`decided_of_frontiers`. Check with `cd lean && lake build Few2Batch`.
Both the decider and `F16.decided` at code 479115926 use only
`propext` and `Quot.sound`.

### 17. #15 decided by tracing successive left scans [lean, 2026-12-31]

For `---0LB_0LC1LC_1RD0LA_1RC0RD`, prove `FrontierSettles` from §9
by looking into the left word. The proof is under
[`Few2/F15/`](../../lean/Decidability/M4N2/Few2/F15/). It covers
arbitrary words on both sides, so the counts of visits in §§7, 12
and 14 play no role.

**The calculation.** Read the left word nearest cell first and write
`a = 110`, `b = 111`, `H(k) = (11)^k a`. Let `G(w)` start in C on
the first cell of `w`, with arbitrary right tape. It can stop (halt
or enter the closed set) or reach the first cell of the right tape
in D with new left word `x` or in C with new left word `b x`.
Abbreviate these returns by `D(x)` and `C(x)`. The first gives a
direct result `T(w) = (0,x)`. For the second, put `100` on the right
and follow the retry on `1x`. If `T(1x) = (k,y)` then
`T(w) = (k+1,y)`. A stopped retry ends the calculation. In particular
`G(11)` returns `C(1)` and the retry on `11` is already in the
closed class `C:1[1]100.*`.

The point of `100` is that `G(b w)` takes three steps to `G(w)`
with just this continuation. Each retry adds two blanks on the
right, which become two ones on the way back. Thus `T(w) = (k,x)`
gives `G(b w) = D(H(k) x)`. With `a` the three steps leave `000`
instead. This changes `D(x)` to `C(x)` and `C(x)` to `D(b b x)`.
Putting these together gives the following rules. A stop propagates
out of each call.

    T(empty) = (0,1)              T(0w) = (0,1w)
    T(1), T(10w), T(11), T(a), T(a1), T(a10w) stop
    T(a0w)   = (k+1,x)            if T(11w) = (k,x)
    T(b w)   = (0,H(k) x)         if T(w) = (k,x)
    T(a a w) = (0,b b x)          if T(w) = (0,x)
             = (1,a H(k) x)       if T(w) = (k+1,x)
    T(a b w) = (1,a 1 x)          if T(w) = (0,x)
             = (1,H(j) y)         if T(w) = (k+1,x) and T(H(k) x) = (j,y)

**The trace.** First take words ending at the last 1 (or empty)
without `00` or `010`. Call them clean. A trace of `w` follows
successive `T` calls on their outputs while the count is zero, up
to a stop or a count of one. A word `y` is ready if its trace
starts with a stop or a count of zero, and `a y` also has a trace.

- From a trace of `w` get traces for `a a w` and `b b w`. On a
  zero count the prefixes exchange places in the next entry.
  On count one the first trace ends with count one, and the second
  continues to a word starting with `a b 10`, which stops.
- In fact `b b w` is ready since `a b b w` stops or gives count one.
  Also, if `w` is ready so is `a a w`.

Induction on a clean word gives a stop or one of two reports.

- `(0,x)` with traces of `x` and `a x` and with `1x` ready.
- `(1,a y)` with `y` ready.

This is why the nested rule closes. For the second report the
nested input is `a a y`. Either `T(y)` stops, or it gives `(0,z)`
with a trace of `z`. In the latter case the nested result is
`(0,b b z)`, hence the final result is `(1,a b b z)` with
`b b z` ready. The cases for `0w` use that a clean nonempty word
beginning with 0 is `01` or `011u`.

**All words.** For a return `(k,x)`, prove by induction on input
length that either `|x| + 2k ≤ |w|` or `0x` is clean. In the
nested rule on `a b w` the first call gives `(k+1,x)`. When the
length bound holds the next input `H(k) x` has length at most
`|w| + 1`, shorter than `a b w`. Otherwise it is clean. Every
rule preserves cleanliness of the output with a leading 0 when
the input is clean, so the second case persists.

Finally, induct on the unprocessed right tape. A return in C can
start a new left scan that includes the next cell, and D crosses
that cell to the right. Both escape on a blank half-tape. This
settles the frontier and `decided_of_frontier` applies.
`lake build Few2Batch` checks `F15.decided` at code 53532600 and
its decider with only `propext` and `Quot.sound`.

### 18. #13 reduced to a recursion on two blocks [lean, 2026-12-31]

For `---1LB_1LC1RD_1LD0LB_1LA0RB` (258390146) use the left word,
nearest first. Start on a zero in B. A scan that returns one cell
to its right comes back in B with left word `010 x`, denoted
`b(x)`, or in D with left word `1010 x`, denoted `d(x)`.
In the former case the length of x is two less than the input
length, in the latter three less. In particular every single
scan terminates. The nested call on a D return uses `10 x`,
one cell shorter than the input of the first call.

Induct on the right half-tape. At its end, B with left word
`010 x` on a blank is in the checked closed set. For D with
left word `10 w` on a blank the first two steps launch the
scan on w with two ones to its right. Crossing them after a
B return settles immediately. After a D return the new w
is `1010 x`, one cell longer than before.

The number of adjacent pairs `11` in w never increases on a
restart, and parsing any such pair during the scan drops the
count. For equal counts, parse until the first pair using
`z = 0` and `p = 10`, with one virtual final blank. Write F
for the resulting return relation. The complete rules needed
in that case are

```
F(z p w)   = b(z w)
F(z z p w) = q(p p x)  if F(w) = q(x) for q in {b, d}
F(p w)     = d(z x)    if F(w) = b(x)
F(p w)     = d(p y)    if F(w) = d(x) and F(p x) = b(y)
F(p w)     = b(p p y)  if F(w) = d(x) and F(p x) = d(y).
```

**Remaining problem.** Prove termination of `w → p p x` whenever
`F(w) = d(x)`. The inductive statement is `F13.AllFinish`.
`lake build Few2Batch` checks `F13.code_decided_of_blocks`,
which turns that hypothesis into a decider on all states and finite
tapes. The proof uses the evtc closed set and no rank certificate.
#13 stays in the open inventory.

### 19. #13, composing restarts before choosing the word [lean, open]

In §18 take out the initial `pp` after the first restart. A step
`E(w) = x` now means `F(pp w) = d(x)`. The input of the next step
has one more cell. Instead of running E repeatedly on w, form the
set of pending requests for n steps independently of w.

**Products.** In `Few2/F13/Requests.lean`, read operations rightmost
first. Lowercase z and p prepend a block (weight 1 and 2). Capital
B and D require the specified F return and give its payload.
H = Dp, I = Bz, J = Dz, U = Bzz and V = Dzz. Whenever a request
succeeds it removes a fixed number of cells.

```
request    B D H I J U V
cost       2 3 1 1 2 0 1
```

By §18, E = Hp has two alternatives, `zppHD` and `pppHDH`.
Start layer 0 with the empty product. To go from a product s to the
next layer, append either alternative on the right. Discard exposed
lowercase letters at the left. Pass a lowercase letter across an
adjacent request by these rules until only requests remain.

```
Bz → I              Bp → ppHD
Dz → J              Dp → H
Hz → zI | pppHDJ    Hp → zppHD | pppHDH
Iz → U              Ip → z
Jz → V              Jp fails
Uz fails            Up → ppB
Vz fails            Vp → ppD
```

Only finite successful rewrites contribute to the next layer.
`Rules.lean` checks both directions of the local rules.
`Normalize.lean` proves that every successful execution admits
a normalization. Give eight units to each node in the derivation of
a return, plus three to B and D, two to H, I and J, one to U and V,
and one per lowercase letter. An applicable choice always exists
that strictly decreases this budget. Conversely every completed
rewrite lifts a successful execution back to the original product.

**Exact criterion.** `Layers.lean` proves `chain_iff`. The first n
steps of E exist on w iff some product in layer n runs on w. Hence
`AllFinish` is equivalent to every w missing some layer
(`missing_iff`). In particular, it suffices to show that for every
m some layer contains only products of cost greater than m
(`code_decided_of_escape`). Apply this with the weight of w.
This sufficient condition on layers is open.

**Example.** Inverting the rules led to the 70-cell payload
`ppzpppzppzppzppzppzpzppzppzpzppzppzppzpzpp`. `Check.lean` gives
a test for one return, sound at any fuel and complete above the
weight of the input. `Example.lean` checks exactly seven E steps,
then a B return. The block derivations embed in the machine with
any further left suffix. From D on the blank with left word
`ppp` followed by this payload, an independent simulation first
reaches each successive new cell on the right in D at steps
261, 350, 1319, 2024, 2601, 3034 and 3131, then in B at 3184.
Lean checks the route and settlement. The step numbers are from
simulation. `cd lean && lake build Few2Batch` checks these results.

### 20. #8 from both ends [Lean, open]

`---1LB_1LC0RD_1LA0LC_1RD1RB`, code 257707655. Both
[reductions](../../lean/Decidability/M4N2/Few2/F8/) cover every starting
state and every finite tape. Words have their nearest bit first.

**From the right end.** In B on the next blank with left word w, the
machine writes 1 and starts C on w. Let G(w) describe the first return
through that word to the right, with tag b or d for the state at the
crossing. Write X = 010, Y = 101 and Z = 011.

    G(Z w) = d(X w)
    G(X w) = d(X x)   if G(w) = b(x)
           = b(Y x)   if G(w) = d(x)
    G(1 w) = d(1 x)   if G(w) = d(x)
           = d(0 y)   if G(w) = b(x) and G(x) = b(y)
           = b(1 y)   if G(w) = b(x) and G(x) = d(y)

Every other case halts. Either return preserves length and decreases
the binary number with its low bit first (`G.falls`). Both recursive
calls are thus on shorter words. A b return reads the written 1 and
walks right in D forever. A d return restarts in B with left word 1x.
In particular, w = 1ᵃ Z u restarts on 1ᵃ⁺¹ X u after 7 + 2a steps,
counting all leading ones in a, including the 1 in the pattern of §3.
For the general start, induct on the remaining right data. All the
leftward excursions from B are instances of G.

Write w → 1x for a restart. Appending 0 or 01 to w preserves the
entire tag and appends the same suffix to any returned word. Other
suffixes also work whenever G(w) returns. Thus the only new case on
appending a cell is G(w) halting and G(w1) = d(x). In that case x
ends in X (`G.fresh`). Indeed every return either ends in X or can
be made leaving the last cell untouched. For the two-call rule, if
the first output ends in X, extending by 01 and then 0 shows that
the second output also ends in X.

So it suffices to prove **Fresh**. Whenever G(w) halts and G(w1)
is d(x X), the restart sequence from 1x is finite. Given that claim,
accessibility is preserved by appending one cell, by induction on
accessibility before appending. The fresh case uses the harmless
suffix X. Induction from the empty word gives all starts
(`termination_iff`, `code_decided_of_fresh`).

The 65-cell word

    11010110101110100101010101001011010010110100100101010101010101011

takes nine restarts and then halts. Removing the last 1 prevents even
the first restart. Discarding X after the first still leaves eight
restarts. The kernel checks all three facts in `Example.lean`.
Separate direct simulation gives the ninth restart at step 991
and the halt at step 1052.

**From the left end.** Scan to the right in D on w. A return across
the starting boundary has state A with 1x on the right, B with 11x
or C with x, denoted a(x), b(x), c(x). Put L = 0111.

    T(1)    = c(01)
    T(10 w) = c(01 w)
    T(11 w) = b(x)    if T(w) = c(x)
            = c(L x)  if T(w) = b(x)
    T(0 w)  = b(x)    if T(w) = a(x)
            = c(0 x)  if T(w) = c(x)
            = a(L y)  if T(w) = b(x) and T(x) = b(y)
            = c(111y) if T(w) = b(x) and T(x) = c(y)

The remaining cases, including empty input, settle by halting or
walking right on blanks. The rules are inductive. Totality means
every call has a finite derivation. It is equivalent to well-foundedness
of the calls, and suffices for the decider by induction on the left word
(`total_iff`, `code_decided_of_total`).

For one kind of nested call the sharp bound is two. Put K(w) = y if
T(w) = c(111y). The seven classes 000, 10, (010 or 0110), 110, 001,
111, 0111, padding missing bits with zeros, have respective heights
1, 0, 2, 0, 0, 0, 1. `Prefix.lean` checks the allowed input and output
classes by induction on the scan. Each K step decreases height, and

    01101011 → 0111001 → 0011

attains the bound. Specifically T(01111w) calls T(01111y) when
T(w) = b(1y). Such a link has w = 11u and y = 11v with K(u) = v.
Thus three consecutive links are impossible (`Link.no_three`).
Other kinds of calls remain. Neither totality of T nor Fresh is
proved. The conditional deciders and proofs use only `propext` and
`Quot.sound`.
