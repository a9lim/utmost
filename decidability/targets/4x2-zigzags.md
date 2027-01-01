# (4, 2): the garbage-eating zigzags T23, T22 and the clean bouncer T13 (2026-12-29)

The zigzags lane, family 6 of `4x2-triage.md` (the holes outside the `hE` group):

```
1LB---_1LC0RC_0RD0LA_0RC1RB   T23 (N)   triage T23/T22, noclosed §7
1LB---_1LC0RC_0RD0LA_0RB1RB   T22 (T)   differs only at D0
0LB---_0LC0RD_1LD1LB_1RB1LA   T13 (N)   the clean (10)^k bouncer; bounce §1, §7, guess, bouncers §5
```

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean], [open], [dead].
Probe scripts: `../docket4x2/zigzags/` (cited below as `zz/`).

## Status

All three are proved in Lean (`ZigzagsBatch`, `lean/Decidability/M4N2/Zigzags/T23.lean` §9,
`T22.lean` §12, `T13.lean` §18). Since 2026-12-31 T22 and T23 share `Zigzags/T22T23.lean` (the
table as `machine e`, the stopping set, the steps but `D0`, the views, the left sweep, the list
algebra and the last layer), and each file keeps its right sweep and phase. T22 needed no length bound: after its first growth the measure is
the cells a round has yet to read (§11). T13's stopping set is the clean bouncer itself (§13); the
machine reduces exactly to a wall model (§15), whose cycles lower a lexicographic measure `(Φ, σ)`
(§16, proved by hand in §17), and the Lean proof follows the per-event form of that measure
(§18).

## Collatz watch

None seen: all three halt, enter `Q` or a clean bouncer, or (T23) escape right.

## 1. T23 `1LB---_1LC0RC_0RD0LA_0RC1RB`: the cycle in cells [hand, ran]

`A0 -> 1LB`, `A1` halts; `B0 -> 1LC`, `B1 -> 0RC`; `C0 -> 0RD`, `C1 -> 0LA`;
`D0 -> 0RC`, `D1 -> 1RB`.

`A` is entered only by `C1 -> 0LA`, which writes 0 on the cell right of `A`. So after the
first step `A` always stands with a 0 on its right; `A` reading 1 halts.

**Left sweep**, `A` on a 0 (a *slot*), the tape to its left `L` read nearest first, to its
right `R`:

- `L = 1 L'` (eat, `A B C`): `A` on the cell of that 1, now 0; `R := 0 R`.
- `L = 0 1 0 L'` (block, `A B C`): `A` on the third cell; `R := 0 1 1 R`.
- `L = 0 1 1 _`: halt (`A` reads the second 1).
- `L = 0 0 L'` (turn, `A B C D B`): the cells `L1 L0 slot` become `0 1 0` and `C` moves
  right onto `R`'s first cell, which is 0. Blanks count as zeros, so the left end is a turn.

**Right sweep**, `C` right-moving on `R`, the tape behind it `P` (nearest first; after a
left turn `P = 0 1 0 L'`):

- `R = 0 0 R'`: on, `P := 0 0 P`.
- `R = 0 1 1 R'`: on, `P := 0 1 0 P` (`011 -> 010`).
- `R = 1 R'` (`C1 -> 0LA`): turn; `A` on `P`'s first cell (always 0), `R := 0 R'`.
- `R = 0 1 0 R'` (`B0 -> 1LC`, `C1 -> 0LA`): turn; cells `0 1 0 -> 0 0 1`, `A` on the first,
  `R := 0 1 R'`. At the right end this writes one new cell.
- `R` blank: `C D C D ...` runs off to the right for ever (the right escape).

One *cycle* is a left sweep, its turn, a right sweep and its turn, from `A` on a slot to the
next `A` that follows a `D`. The model above agrees with the machine on 20,000 random
`(L, R)` of up to 12 cells each (`zz/cyc.py`, 0 mismatches; 12,996 cycles, 3,939 halts,
3,065 escapes).

The clean bouncer at its `A` visits: `L = (010)^k` (then blank), `R = 0 1`, and one cycle
gives `L = (010)^(k+1)`, `R = 0 1`.

## 2. T23 and T22: the invariant `Q`, and where runs go [hand, ran]

`Q` is the set of configurations whose left side holds no `11`:

```
A: head 0 and L 11-free      B: L 11-free
C: head::L 11-free           D: L[0] = 0 and L 11-free
```

Closed under every transition of both machines, and halt-free (the only halt is `A1`, and an
`A` in `Q` reads 0) [hand]. Every left-frontier configuration except `A:[1]` is in `Q`.
For T23 add the right escape `RE = CD:.*[0]` (C or D with blank to the right). utmost
accepts `Q ∪ RE` as a closed set (`zz/q23.txt`, 3x2 sides), but the rank over it leaves 9
class transitions, all next to an `11` on the left (`A:11[0]`, `B:11[1]1`, `D:11[0]1`, ...);
runsides over it, six `L/R` pairs, leave 49 to 59 [ran].

Fates of random runs (`zz/cls.c`): T23, 300,000 starts up to 40 cells, 50,000 steps: halt
115,502, right escape 93,578, enter `Q` 90,920, neither 0. T22, 100,000 starts, 100,000
steps, no escape: halt 51,600, `Q` 48,400, neither 0 [ran]. Cycles until `Q`, halt or escape
grow about linearly in the span (60 at most for span 30). So both machines are decided by
`runUntil (halted ∨ Q ∨ RE)`, given that every run reaches the stop set: the whole problem is
the termination of the phase outside `Q`.

## 3. T23 in gaps [hand, ran]

Write a half tape as its gaps, the zeros before each 1, nearest first. A *barrier* is an
`11` in `L`, a gap 0 past the first. The left sweep runs a carry `c`, starting at `L`'s
first gap: `c = 0` eats the 1 (`c :=` next gap); `c = 1` blocks if the next gap `g >= 1`
(`c := g - 1`) and halts if `g = 0`; `c >= 2` turns, splitting the gap `c` into `(1, c-1)`.
So a left sweep passes gaps of 1 and some of 2, turns at the first gap it enters with
`c >= 2`, eats a barrier it reaches with `c = 0`, and halts at one it reaches with `c = 1`.

The right sweep runs on `R`'s gaps: an even gap is crossed two zeros at a time and ends in
`t1` (the 1 eaten); an odd gap followed by gap 0 (`0^odd 1 1`) is crossed and its second 1
eaten (`011 -> 010`), the carry restarting at the gap after; an odd gap followed by a gap
`>= 1` ends in `t0`, the 1 moving one cell right. Right-sweep output (`00`, `010` tokens)
never holds `11`.

Two modes recur outside `Q`: the clean mode `L = (1, 2^k, g, ...) -> (1, 2^(k+1), g-2, ...)`
with `R = 01` moving right one cell a cycle, and a glider `L = (2, x, ..) <-> (1, 1, x, ..)`,
`x` falling one per two cycles, with a 1-wall growing on the right.

## 4. T23: the tape from the barrier rises lexicographically [ran, hand]

Fix the nearest barrier and read the tape from just right of it, the head cell as 0, as a
0/1 word `w`. Over a cycle that keeps the barrier count `nb`:

- `nb` never rises (12,440 cycles keep it, 961 lower it, none raise it; `zz/region.py`).
- `w` rises strictly in lexicographic order (1 > 0), the first difference a 0 turned to 1
  at the left turn's cell: 12,675 of 12,675 (`zz/absw.py`). [hand: the turn's cell is the
  leftmost cell the cycle writes, and the turn writes a 1 on a 0 there.]

So `(nb, w)` is a measure, and termination outside `Q` reduces to a bound on `w`'s length
`N` (barrier to last 1). `N` grows only by the right turn `010 -> 001` at the last 1, one
cell a cycle. Measured: `N_t - N_0 <= Z_0 / 2` in every phase seen (`Z` = zeros of `w`;
30,000 phases up to span 30, structured and uniform starts; `zz/gbound.py`). The worst
growth is the clean mode eating a long zero run, two zeros a cycle for one new cell.

What does not bound `N` [dead]:

- Any potential in counts of 0s and 1s (left and right of the head or together): the turn
  makes a 1 every cycle and the eats unmake them, and in the clean mode ones accumulate one
  a cycle with no eats, so the count of ones would need a non-positive weight.
- Linear potentials in pattern counts of length up to 4 over `w` plus radius-2 local terms,
  non-increasing with `N`'s weight 1: feasible on 755 cycles of span 10
  (`N + #l00 + #l000 + #l001 + 2 #r00 + #r1 + 4 s0`) but infeasible at span 12 and 14
  (`zz/lp6.py`, `zz/lp7.py`). `N + #00` holds in both modes but rises when a left sweep eats
  ones (`001[0]011011 -> 0100[0]01011`).
- A strict linear potential (no lex): 805 of 2,000 at span 13 (`zz/lexlp2.py`).
- Additive potentials over gap features with non-negative count weights: infeasible
  (`zz/lp3.py`); with free signs feasible but unbounded below (`zz/lp2.py`).

## 5. T23: the left turns stay inside the phase's starting tape [ran]

A *phase* runs from an `A` visit where the nearest barrier changes to the next such change.
Let `E0` be the end of the tape (one past the last 1) at the phase's first `A` visit. In
every phase seen, every left-turn cell (the cell the turn makes 1, i.e. `B` reading 0 with a 0
on its left) lies left of `E0`: 2,246,001 turns over 1,000,000 starts of span up to 60 in
any state and head position, uniform and run-structured, and 1,787,300 more over 300,000
starts of span up to 120 (`zz/pmax3.c`; the largest is
`E0 - 1`, only on cycles that end in the right escape).

With §4 this would finish T23: within a phase the first difference of a cycle is a left-turn
cell, so the prefix of `w` up to `E0` rises lexicographically every cycle, and a phase lasts
at most `2^(E0 - barrier)` cycles; `nb` never rises; so every run outside `Q` halts, escapes
or enters `Q`. The decider is `runUntil (halted ∨ Q ∨ RE)`. What is missing is a proof of
the turn bound. What the fresh zone (cells `>= E0`) holds at `A` visits [ran, 20,000
phases]:

- head left of `E0`: a suffix of `(011)* 01` (`<`, `<1`, `<01`, `<101`, `<1101`, ...);
- head at or past `E0`: a suffix of `(010)*`, then `[0] 0 1`, and the `(010)*` stretch ending
  at the head reaches at least 7 cells left of `E0` (3,214 such visits, `zz/i2.py`).

That language is not closed by itself. A left turn at `E0` needs the fresh zone to start
`0 (010)*` behind the head and the cell `E0 - 1` to be 0; reachable runs never pair them, but
an abstract run with an arbitrary left side and arbitrary arrival modes of the right sweep at
the window (`zz/absbfs.py`, windows of 1 to 4 old cells) reaches such states. The cells just
left of `E0` carry 1-walls from the glider (`<111111 | 1`, `<011011 | 01101`, `zz/i1.py`), so
an invariant has to describe the wall and block regions across `E0`, with the right sweep's
parity where it crosses. A marked machine (the cell `E0` as a third and fourth symbol, the
side of the mark in the state) would let a closed-set search do this, but at 8 states and 4
symbols it is past utmost's 16-cell tables [open].

## 6. T22 [ran]

T22 (`D0 -> 0RB`) has the same `Q` and the same left sweep. Its cycles (by simulation, `A`
after `D` to the next) also raise `w` lexicographically: 8,071 of 8,071 (`zz/t22lex.py`). But
its right sweep turns back at the blank end instead of escaping and grows the tape there by
up to 4 cells a cycle, and its left turns do run past `E0` (up to `E0 + 103`; `zz/pmax3.c`
with `D0 -> 0RB`). A typical phase converts a wall `(011)^j` into `(001)^j` three cells a
cycle, grows at the right end, and halts (`zz/t22show.py`):

```
 11 nb=1 N=29 001001001000[0]0001101101101101
 15 nb=1 N=29 0010010010010010010010001[0]001
 16 nb=1 N=33 001001001001001001001001000100[0]01
 21 nb=1 N=40 0010010010010010010010010010010010010[0]01   then halt
```

So T22 needs its own length bound; §5's does not carry over.

## 7. T13: the same kind of measure, read from the far end [ran]

T13 (`0LB---_0LC0RD_1LD1LB_1RB1LA`) is a two-sided bouncer, so there is no barrier to anchor
at; but the tape read from the *far* end inward behaves like T23's. Take a snapshot each time
the head steps left of the leftmost 1 (a left-frontier visit) and compare consecutive
snapshots from the rightmost 1 leftwards (`zz/t13lex.c`, `zz/t13lexb.c`; 5,000 random starts
of span up to 30 in any state and head cell, 20,000 steps, the first two snapshots skipped):

- the right end moved (the tape grew there): 193,969 transitions, the first difference
  always a 0 turned to 1 (the new cell);
- the right end fixed: 4,453 rise (0 to 1 at the first difference), 152 change only the
  leftmost cell (a near-end `11` eaten: `011...` to `0*1...`), and none fall once that cell
  is left out of the comparison.

Read from the left end at right-frontier visits it fails (1,003 falls), as T13's sweeps are
not symmetric (the right sweep complements what it crosses, the left sweep only reads). So a
candidate garbage measure for T13 is lexicographic from the right end at left-frontier
visits, with the near-end cell as a second component, while the right end stays put; what
bounds the right end's moves is the same open question as T23's `E0` [open, a lead].

## 8. T23: the turn bound, proved by hand (zigzags2 lane, 2026-12-29) [hand, ran]

Scripts of this section: `../docket4x2/zigzags2/` (cited as `zz2/`).

**Two stacks.** At an `A` visit write `L` (left of the slot, nearest first) and `R` (right of it).
A cycle is a pop-push exchange between them:

- left sweep: `L = τ_1 … τ_k 00 L'` with `τ_i ∈ {1, 010}` (eat, block); the turn leaves
  `L_mid = 010 L'` and `R_mid = ψ(τ_k) … ψ(τ_1) R`, with `ψ(1) = 0`, `ψ(010) = 011`;
- right sweep: `R_mid = σ_1 … σ_j ρ R''` with `σ ∈ {00, 011}`, `ρ ∈ {1, 010}`; then
  `P = χ(σ_j) … χ(σ_1) L_mid` with `χ(00) = 00`, `χ(011) = 010`; for `ρ = 1`,
  `L := P[1:]`, `R := 0 R''`; for `ρ = 010`, `L := P`, `R := 01 R''`.

**Eats are isolated in a phase.** Two consecutive eat tokens are an `11` in `L`, i.e. the nearest
barrier. So inside a phase every eat token is followed by a block, `ψ(τ_k) … ψ(τ_1)` has no `00`,
and the right sweep passes it only if `τ_2 … τ_k` are all blocks. If some `τ_i` with `i ≥ 2` is an
eat (case (i), `i*` the largest), the sweep pops `(011)^(k-i*)`, then `00`, and stops (`t1`) at the
first 1 of `ψ(τ_(i*-1))`:

```
L_new = 0 (010)^(k-i*) 010 L'      R_new = 0 1 ψ(τ_(i*-2)) … ψ(τ_1) R      slot_new = slot_(i*-2) - 2
```

(`slot_i` = the slot after `i` tokens, `slot_0` the start). Otherwise (case (ii)) it arrives at `R`
aligned (`τ_1` a block or `k = 0`) or one zero short (`τ_1` an eat).

**Three stages.** In-phase cycles fall into stages, checked on 60,000 random phases with zero
exceptions (`zz2/stages.py`):

- **Pre** (until the first `t0` at the right end): `M = max(N, slot + 1)` never rises (`N` one
  past the last 1), since 1s are written only at or left of the slot and by a `t0` that is not at
  the end. So turns are `< slot < M ≤ E0`.
- **Clean** (from a `t0` at the end, a growth): `R = 01`, `L = (010)^a Z` with `a` maximal,
  `slot − 3a ≤ E0 − 2`, and `a ≥ 1` or `Z = 00…`. Cases on `Z`: `00` turns at
  `slot − 3a − 1` and grows again (`slot − 3a` falls by 2); `011` halts; `11` eats the barrier;
  `1` (with `a ≥ 1`) is case (i), the break.
- **Glider**: `G1` (`L = 001…`, `R = 010…`, `slot ≤ E0 − 1`) goes by `T t0` to `G2`
  (`L = 0101…`, `R = 01…`, slot + 1), and `G2` (block then eat) is case (i) back to `G1` at
  `slot − 2` or less. The break lands in `G1` at `slot ≤ h − 3a + 1 ≤ E0 − 1`.

So `Pre ∨ Clean ∨ Glider` holds at every in-phase `A` visit, and in each stage the left turn is
at a cell `≤ E0 − 1`. With §4's lexicographic rise this finishes T23 on paper: a phase lasts at
most `2^(E0 − barrier)` cycles, `nb` falls at each phase end, and every run halts, escapes or
enters `Q`. (The lane's abstract BFS missed this because its window took arbitrary arrival modes
with arbitrary old cells left of `E0`; what closes is a joint pattern on both stacks' tops.)

## 9. T23 in Lean (zigzags2 lane, 2026-12-29) [lean, ran]

`lean/Decidability/M4N2/Zigzags/T23.lean` (about 1,160 lines), root `lean/ZigzagsBatch.lean`,
Lake target `ZigzagsBatch`, row in `../data/4x2-zigzags-proved.tsv`. `lake build ZigzagsBatch`
on the Mac: 18 jobs, under a second of wall time once `Utmost` is built. `#print axioms` on
`decided`: `[propext, Quot.sound]`; `code_eq : machine.code = 4119629530` by `decide +kernel`.
The decider is `Utmost.decideByStop` with the stopping set `N = Q ∪ RE` written as a Boolean
predicate (`Utmost/Local.lean`, `machineDecidedBy_of_stop`), so no automaton certificate is
involved; `N_step` is the hand closure of §2.

The formal proof follows §8 but needs less of it. The turn bound to `E0` is not used as such:
each stage gets its own measure, and the stages only go forward.

- **Pre** (`pre`): with `K` the extent at the phase's start (`|x| + 1 + len1 R`, `len1` the length
  up to the last 1), the invariant is `|x| + 1 + len1 R ≤ K`, and the measure is
  `2^K − val K w`, `w` the tape read from the barrier and `val K` its first `K` cells as a
  binary number. Every cycle that is not a `t0` past the last 1 keeps the invariant (`rtail`, and
  case (i) directly) and leaves the cells up to the left turn's `1` as they were
  (`x_new = S ++ 1 :: 0 :: x'` where `x = tokL ts ++ 0 :: 0 :: x'`), so `val` rises (`val_up`).
- **Clean** (`clean`): `x = (010)^a ++ z` with `0 < a` or `z = 00…`, right side `0 1` then blanks;
  induction on `|z|` (a growth takes `00` off `z`, a further `010` moves into the blocks).
- **Glider** (`glider`): `x = 0 0 1 ++ y` with `0 1 0` ahead; induction on `|y|`, which falls by at
  least one over the two cycles back to the same shape.
- **Phases** (`phase`, `main`): the outer induction is on the length of what lies beyond the
  barrier, which a phase never reads and which the next phase starts on.

Checks beyond the kernel: `decider` evaluated with `#eval` on 600 random configurations (each
state, up to 13 cells a side) agrees with a 100,000-step Python simulation on all 600 (249
halt).

Two things in Lean 4.32 that brought `Classical.choice` into the axioms, worth knowing for the
next hand proof: `simp` on a `BEq` test of `Fin` values (`(0 : Fin 2) == 0`), whose
`LawfulBEq` instance is classical (testing with `decide (x = 0)` avoids it), and `omega` on a
goal that is not arithmetic (it negates the goal classically; `exfalso` first avoids it).

## 10. T22: the same pre and clean stages, a wall instead of the glider (zigzags2 lane) [hand, ran, open]

Scripts `../docket4x2/zigzags2/` (`m22.py` and the T22 probes beside it).

**Right sweep.** `D0 -> 0RB` changes only the right sweep. From `C` at a token boundary:
`1` turns (`t1`); `0 1 1 -> 0 1 0` and `0 1 0 -> 0 0 1` (`t0`) as in T23; and three new tokens,
`0 0 1 -> 0 0 0` (on), `0 0 0 1 -> 0 0 1 0` (on), `0 0 0 0 -> 0 0 0 1` with `A` on the second cell
(`tb`, a turn). So the sweep never escapes: on blanks it turns, writing a 1 three cells on.
`m22.py` (the token cycle) agrees with the machine on 20,000 random cycles [ran]. The left
sweep and `Q` are T23's, and so is the parse of the left sweep's output: eats are isolated, so
case (i) (the last eat not first) has the sweep cross `(011)^(k-i*)`, read `0 0 1` (the eat's 0
and the next block's `0 1`) and turn on that block's last 1:

```
L_new = 0 0 (010)^(k-i*) 010 L'      R_new = 0 ψ(τ_(i*-2)) … ψ(τ_1) R      slot_new = slot_(i*-2) - 1
```

**What carries over from §8/§9** [ran]:
- *Pre*: the extent `max(N, slot + 1)` never rises before the first `t0` or `tb` past the last 1,
  and that event leaves `R = 0 1` (20,000 phases of span up to 20, no exception; `stages22.py`).
  So `pre` of the Lean proof should go through with `rtail` extended by the three new tokens.
- *Clean*: T23's clean bouncer is T22's (`L = (010)^a Z`, `R = 0 1`, each `0 0` heading `Z` a new
  block).

**What does not.** The break from clean (an eat after the blocks) is case (i), and in T22 it
leaves the blocks on the right as a wall, `R = 0 ψ(pre) 0 1`, `(101)^j` when `pre` is all blocks.
The next cycles turn at once (`L = 0 0 …`) and move the wall back to the left one token a cycle
(a block by `0 0 1` and `t1`; an eat by `0 0 0 1` and `t1`, after which `L` starts with an eat);
an empty wall ends in `tb`, back to clean with `Z = 0 0 0 …`. A typical long phase has
`(001)^m` from the barrier and a defect that moves three cells left per round while the right end
grows by six (§6's picture; `phases.py`), so `E + 2 · (defect position)` is constant there. But
the rounds nest: of 30,484 successive breaks from clean, 4,781 turn right of the previous
break's turn cell (small breaks inside a long round; `rounds22b.py`), and the written region
past the frontier takes 741 shapes in 20,000 phases (`post22.py`, runs compressed). So neither a
rigid set of shapes as in T23 nor a frontier that moves left at every break closes T22.

**The length bound, measured**: the extent grows by at most 2.75 times the phase's starting
extent (20,000 phases of span up to 30; 2.43 times over 4,000 of span up to 60), with at most
1,163 cycles a phase (`bound22.py`). Every phase halted or ended; no Collatz-like behaviour.
What is left is a proof of a linear bound like this, or a measure on rounds that sees the
nesting. With it, T22 would follow as T23 does: the lexicographic rise of §6 below that bound.


## 11. T22: after the first growth a round never reads past its own turn (zigzags3 lane) [hand, ran]

Scripts `../docket4x2/zigzags3/` (cited as `zz3/`): `t22.py` (helpers), `roundmodel.py` (the
round map below, checked against the machine), `roundcheck.py`.

**No length bound is needed.** Call a configuration *clean* when `A` is on a slot with only `0 1`
then blanks to its right, and `L = x ++ 1 1 ++ L'` (`x` between the slot and the barrier). The
left sweep parses `x = tokL ts ++ 0 0 ++ x₂` (or reaches the barrier, or halts). Claim: the run
from `clean(x)` reaches `clean(tokL ts₂ ++ x₂)` for an explicit `ts₂`, never reading `x₂` on the
way. So after the first growth a phase is a sequence of *rounds*, each consuming the part of `x`
up to its first `0 0` and leaving fresh tokens in its place, and the outer measure is `|x₂|`,
which falls by at least 2 a round, as in T23's `main` with the barrier. The extent grows a few
cells a round; nothing bounds it in advance and nothing has to.

The round, by the shape of `ts` (`forms`, eats isolated):

- (a) `ts = blk^k`: the clean growth, `x₂' = tokL blk^(k+1)` (one cycle).
- (b) `ts = eat blk^k`: one cycle to `0 0 0 0 (010)^(k+1) x₂` (the right sweep reads `0 0 1` then
  four blanks, `tb`), then two clean growths: `ts₂ = blk^(k+3)`.
- (c) `ts = pre ++ [blk, eat] ++ blk^m` (case (i)): the break leaves `L = 0 0 ++ Y`,
  `Y = (010)^(m+1) x₂`, `R = 0 ψ(pre) 0 1`. The wall is then read from the end of `pre`
  (nearest the break) by a two-mode transducer, `L = 0 0 Y` (normal) or `1 0 0 Y` (eat mode),
  each step prepending tokens to `Y`:

  | mode | wall reads | cycles | prepends | mode after |
  | --- | --- | --- | --- | --- |
  | normal | `blk` | 1 (`001→000`, `t1`) | `blk` | normal |
  | normal | `eat` then `blk` | 1 (`0001→0010`, `t1`) | `blk` | eat |
  | eat | `blk` | 1 (eat, turn, `0001→0010`, `t1`) | `blk` | eat |
  | eat | `eat` then `blk` | 2 (`tb`, then `011→010`, `t1`) | `eat blk` | eat |

  and it ends, with `R = 0 1`, in `E1 = 0 0 0 0 0 1 0` (normal, wall empty), `E2 = 0 0 1 0 0 0 1 0`
  (normal with a last `eat`, or eat mode with the wall empty) or `E3 = 0 0 1 0 0 1 0 1 0` (eat
  mode, a last `eat`). These resolve in a few rounds of their own to `blk^3`, `blk^5` and
  `blk^4 eat blk` before `Y`. So `ts₂ = res ++ out ++ blk^(m+1)`.

Checked: the round map against the machine on 20,000 random clean states (6,297 (a), 5,972 (b),
4,477 (c), every target clean state reached; `zz3/roundmodel.py`), and iterated to the end of
the phase on 5,000 more, outcomes identical and at most `|x| / 2` rounds (`zz3/roundcheck.py`).

The "nested rounds" of §10 are the endpieces: `E2` and `E3` hold a `blk eat` that breaks again,
one or two rounds right of the round's own break, and then resolve. The 741 shapes are the many
token lists `out` a wall can leave; every one is a token list, so the next round's left sweep
reads straight through it into `x₂`.

**Before the first growth** nothing changes from §10: T23's `pre` measure (`2^K − val K w`, the
extent `≤ K`) carries over once the right sweep has the three new tokens, and the cycles of a wall
in this stage are just more `pre` cycles. A `tb` past the last 1 is a growth like a `t0` there,
and both leave `R = 0 1`, a clean configuration. So the Lean proof is T23's with `clean` and
`glider` replaced by the round induction on `|x₂|`, an inner induction on the wall, and the
three endpieces.

## 12. T22 in Lean (zigzags3 lane, 2026-12-29) [lean, ran]

`lean/Decidability/M4N2/Zigzags/T22.lean`, in `ZigzagsBatch`, with its row in
`../data/4x2-zigzags-proved.tsv`. `decided : MachineDecidedBy (TM.ofCode 4 2 4119629513) decider`,
`code_eq : machine.code = 4119629513` (the code of line 238 of `../data/4x2-holes.tsv`), axioms
`[propext, Quot.sound]`. `lake build ZigzagsBatch`: 19 jobs, T22's module 0.9 s, about 560 MB
peak. The decider, `#eval`ed on 300 random configurations, agrees with a plain 2,000,000-step
simulation on every one (139 halt; `zz3/` scratch, not kept).

The stopping set is `Q` alone (T22 has no escape: `D0 → 0RB` turns back on blanks), so `N_step`
is T23's without the escape disjunct. The proof follows §11:

- **Right sweep.** `RT` has three passing tokens (`0 1 1`, `0 0 1`, `0 0 0 1`, written back as
  `0 1 0`, `0 0 0`, `0 0 1 0`); `rparse` stops at a `1` (`t1`), at `0 1 0` with a blank after it
  (`t0`) or at four blanks (`Z4`, `tb`: seven steps, `A` on the second blank and a 1 on the
  fourth). The primed steps `cr0'`, `dr0'`, `br0'` read a blank past the end of a list.
- **Cycles.** `cyc_a` and `cyc_b` are T23's; `cyc_c` (the break) ends with `A` on a slot,
  `L = 0 0 (010)^(m+1) Y`, `R = 0 ψ(pre) R`. `grow` is a clean growth.
- **The wall.** `Hy L Y` says every clean configuration `tokL ts ++ Y` reaches the end; `hy_pre`
  moves tokens into `Y`. `wall` proves both modes at once, by induction on the length of `pre`
  read from its end (`List.eq_nil_or_concat`, `iso_mid` for the block before an eat): the four
  steps `ws_nb`, `ws_ne`, `ws_eb`, `ws_ee` and the three ends `wend0`, `wend1`, `wend2`, which
  leave `E1`, `E2`, `E3`, resolved by `res1`, `res2`, `res3` (two growths; a growth, a break
  with nothing before it and `res1`).
- **Rounds.** `post` is the induction on `|x|` with `ts` free: barrier → `pend`, halt → `phalt`,
  (a) one `grow`, (b) `cyc_b`, `0 0 1` and `tb`, two `grow`s, (c) `cyc_c` then `wall` with
  `Y = (010)^(m+1) x₂`, its `Hy` from the induction hypothesis.
- **Before the first growth.** `rtail` and `pre` are T23's with the escape and `cleanForm` gone:
  a `t0` or `tb` past the last 1 goes to `post` with `ts = []`; a `tb` before it is one more
  `pre` cycle with `S = 0 :: chi ss [] ++ U ++ [0]`, `Rn = 1 :: T`, and its extent comes out
  exactly at the bound. In case (b) the right sweep starts on `0 0 R` (D0 now goes to `B`).
- **The rest.** `right_any` is shorter than T23's: `B` on blanks writes a 1 and turns on it within
  six steps (`br_nil`), so every right-moving state reaches `A` on a slot or a halt.


## 13. T13: the stopping set is the clean bouncer itself (zigzags3 lane) [hand, ran]

Scripts `../docket4x2/zigzags3/t13.py` (simulator, `inN`), `t13n.py`.

T13 (`A0 0LB, A1 halt; B0 0LC, B1 0RD; C0 1LD, C1 1LB; D0 1RB, D1 1LA`) has no `Q`-like local
invariant (`D0` after a left turn writes a 1 beside whatever is there), but its clean bouncer is
a closed set with a short description. With `p l` for `l ∈ (01)* 0*` and `q l` for
`l ∈ (1 (01)* | ε) 0*` (half-tapes nearest first, trailing blanks free):

| state | head | left | right |
| --- | --- | --- | --- |
| `A` | never | | |
| `B` | 1 | `1 :: l'`, `p l'` | `p` |
| `B` | 0 | `q` | `q` |
| `C` | 1 | `p` | `p` |
| `C` | 0 | all blank | `0 :: r'`, `q r'` |
| `D` | 0 | `p` | `q` |

Closed by hand, case by case (each of the six rows' one transition lands in a row), and it holds
neither `A` nor `D` on a 1, so nothing in it halts. Random starts (`t13n.py 1 3000 20 200000`):
899 halt, 2,101 enter it, none do neither within 200,000 steps, the latest entry at step 1,161,
and no run leaves it in the 30 steps checked after entry.

## 14. T13: what is proved, and a lead for the reach half (zigzags3 lane) [lean, ran, open]

**Proved.** The stopping-set half, first as scratch (`zigzags3/T13N.lean`, since folded into
`lean/Decidability/M4N2/Zigzags/T13.lean`, §18): `machine`, `code_eq : machine.code = 825667178` (line 275 of
`../data/4x2-holes.tsv`), section 13's `N` with `p` and `q`, `N_step` (closed) and `nonhalt`, all
on `[propext, Quot.sound]`. What a `decided` theorem still needs is `reaches_all`: every run halts
or enters `N`. With it, the module is T22's last twenty lines.

**Why T22's argument doesn't carry over.** T22's rounds were local: a round never read past its
own first turn. In T13 both sweeps pass through garbage. The right sweep tunnels through odd
domains (bounce §3, R2), and the left sweep's LB1 and LC1 move a wall one cell left and go on.
So a sweep can touch walls anywhere in the hull, and a token transducer that reads only up to the
first `0 0` has no analogue.

**A monotone quantity** [ran]. Take the walls (two equal neighbours) strictly inside the hull,
sampled at left-sweep steps (`B` on 0 or `C` on 1, when no riding wall exists). Their rightmost
one, `R`, never moves right after start-up (`zz3/t13walls2.py 2 1000 30`):

- 1,000 runs, 51,451 samples. 12 rises, all within the first 6 steps, before the second right
  turn; none after.
- 2,173 drops, with at most 19 right turns (R1) between consecutive drops.

So after the first right sweep, everything right of `R` is one clean domain up to the right end.
This matches bounce §3's "static walls only move left", now with LB0's new walls included: they
never appear right of `R`. On paper this should follow from the event table: every event moves
walls left or annihilates them, and LB0 creates walls within two cells left of the wall it sits
at. Not yet proved.

**What doesn't fall per bounce** [ran, dead]. `zz3/t13race.py 3 600 30`, 1,109 pairs of
consecutive R1 turns. None of these is monotone:

- `R − hull_left` (from −22 to +4)
- `L − hull_left`, with `L` the leftmost interior wall
- the garbage span `R − L` (+1 in 137, +2 in 46, +4 in 35)
- the wall count `W` (+1 in 161)

The hull's left end recedes about two cells a bounce, as fast as the walls drift. So `R` alone
is no measure: it is not bounded below in absolute terms. What's needed is a frame in which `R`
is bounded below, or section 7's lexicographic rise read from `R` (not from the hull's right
end) with a bound on how far the left end can recede before the garbage is gone. Both come down
to the bounce map (bounce §7's "bounce as a step"), which is still not started.

## 15. T13 in walls: a model of one turn-to-turn cycle, exact (zigzags4 lane, 2026-12-29) [hand, ran]

Scripts `../docket4x2/zigzags4/` (cited as `zz4/`). A *wall* at `i` is a pair of equal neighbours
`c_i = c_(i+1)`; its type is that common value (`00` or `11`). The blank sea is a `00` wall at every
position. The machine reduces to rules on the wall set, with the head only ever starting a sweep.

**Right sweep** from `D` on a 0 at `s`: toggles the wall at `s − 1`; every `11` wall right of `s`, up
to the first `00` wall, moves two cells left and becomes `00` (R2); that first `00` wall is removed
(R1), and the left sweep starts with `B` on the cell right of it. In cells: the sweep reads the
alternation `0 1 0 1 …` from `s`, a `11` wall is `D` reading 1, a `00` wall is `B` reading 0.

**Left sweep** from `B` on a 0 at `x`: it reads `0 1 0 1 …` leftwards and stops at the first wall
`y < x`. A `11` wall is always met by `B` (B reads 1), a `00` wall by `C` (C reads 0). With `f` the
distance from `y` to the next wall left of it (the length of the domain beyond):

| wall | `f` | event | effect | then |
| --- | --- | --- | --- | --- |
| `11` | ≥ 2 | LB1 | `11@y → 00@(y−1)` | continue from `x = y − 1` |
| `11` | 1 | LB0 | remove `11@y`, `11@(y−1)`; toggle `y − 2` (as `00`) | right sweep from `y + 2`, no toggle |
| `00` | 1 | LC0 | remove `00@y`, `00@(y−1)`; toggle `y − 2` (as `11`) | right sweep from `y + 1`, no toggle |
| `00` | 2 | halt | `C0 D1 A1` on `1 1 0 0` | |
| `00` | 3 | LC1 | `00@y → 11@(y−1)` | continue from `x = y − 3` (the next wall, `00`, is jumped unchanged) |
| `00` | ≥ 4 | LC1* | `00@y → 00@(y−3)`; toggle `y − 4` (as `00`) | right sweep from `y − 1`, no toggle |

LC1* is LC1 followed by an LB0 out of phase and an R2 (`C0 D1 A0 B1 D0 B1 D1 A0 B1 D0 B1 D0`); the
toggle at `y − 4` creates a `00` wall when `f ≥ 5` (the only event that adds a wall) and removes a
`11` wall when `f = 4`. "No toggle" means the turn's own temporary wall at `s − 1` is the one the
sweep's start removes.

Checked: `zz4/wallmodel.py` runs one cycle (left sweep, its turn, the right sweep to its R1) in the
model and on the machine from random tapes (span up to 80, `B` on a 0 anywhere): 60,000 cycles, every
one agrees on the wall set and the R1 cell or both halt [ran].

Consequences, read off the table [hand]:
- Walls only move left. A wall is created only at `y − 4` beside the wall just moved to `y − 3`, so
  the rightmost interior wall `R` never moves right (§14's lead, now with its reason).
- Read from the right (rightmost first), the list of wall positions falls lexicographically at every
  event: a removal or a left move lowers an entry, and a creation sits left of an entry that just fell.
  Not a measure by itself, since positions are not bounded below (the left end recedes).
- The right sweep never escapes: the right sea is a `00` wall.

## 16. T13: a measure for the wall cycle, `(Φ, σ)` (zigzags4 lane, 2026-12-29) [hand, ran, open]

Script `zz4/measure.py` (the model of §15 with the measure below and both checks). State: the walls,
seas included (every position `≤ L` and `≥ H` is a `00` wall, `L`/`H` the sea edges), and `x`, where
the next left sweep starts. `P` = interior walls `< x`, `U` = interior walls `≥ x`.

**Invariant** `Inv` [ran]: `L + 2 < x ≤ H`, no wall at `x − 1` or `x − 2`, and a wall at `x` (if any)
is `00`. Every cycle's R1 leaves it (§15: R1 removes the wall at `x − 1`), and every cycle from an
`Inv` state lands in an `Inv` state. Start states with an arbitrary `x` (inside a sea, beside a
wall) are not covered; one cycle from them reaches `Inv`.

**Blocks.** A block is a maximal run of consecutive interior walls (gap 1), so all one type; in
cells it is a run of `n + 1` equal symbols. No block straddles `x` (no wall at `x − 1`). The left
sweep only passes singleton blocks (LB1 needs `11` with `f ≥ 2`, LC1 a `00` with `f = 3`); the right
sweep passes whole `11` blocks (each lands two left as a `00` block) and deletes the leftmost wall of
the first `00` block.

**The measure.** With `n` a block's length and `g` its left gap (to the previous block's last wall,
or to `L`):

```
Φ = [first interior wall is 00] + Σ_blocks (2n + 2·[11, or in P]) + c(last block)
c = −4  if the last block is 00, in P, n ≥ 2
    −2  if it is 00, in P, n = 1, g ≥ 4;   or 11, in P, n = 1
    +2  if it is 11, in U, n = 1, g = 3
     0  otherwise
σ = Σ_interior 2^(p − L)
```

`Φ ∈ ℕ` (every block's share stays `≥ 0`), and `Φ = 0` exactly when no interior wall is left.
The last block is in `P` exactly when `U` is empty, i.e. it is the first thing the next left sweep
meets; its corrections price the turn it is about to make (LC0, LC1*, LB1).

**The claim** [ran]: from an `Inv` state, one cycle (a) halts, or (b) recedes the left sea (`L` drops
by 3 or 4, a *visit*) and lowers `Φ`, or (c) keeps `L` or raises it (the sea absorbing a wall) with
`Φ` not rising and `σ` falling. So `(Φ, σ)` falls lexicographically at every cycle, and every run of
the wall model from an `Inv` state halts or empties the interior. (Between visits `σ` alone suffices:
every cycle moves some wall left or deletes it, rightmost change first, and `L` does not drop.)

Checked:
- exhaustively, every `Inv` state with interior walls in `[L + 2, L + 16)`, right-sea gap `≤ 8`, every
  head `x`: 310,000 cycles (45k of them halt), no exception, the invariant kept every time; to
  `[L + 2, L + 20)`, gap `≤ 9`: 7.0 million cycles (1.17 million halt), no exception for `Φ`, `σ`
  or `Inv` (about 25 CPU-minutes);
- random `Inv` states, interior span 14 to 60: 300,000, none;
- along 9,000 random machine runs (span up to 80), every cycle after the second; on 3,000 of them
  every cycle after the first.

**How it was found** [ran]. `Q = 2W + [first wall 00]` (`W` the interior wall count) already does
most of it, by hand from the event table: per cycle `ΔW ≤ 0` unless the cycle is an LC1* with
`f ≥ 5` whose right sweep reaches the right sea (`ΔW = +1`), visits lower `Q` by 1 or 2 (the first
wall is either a `11`, which LB1 makes `00` and the visit's R1 deletes, or a `00` at gap 3, which LC1
makes `11` while R1 deletes the old sea edge), and nothing else moves the indicator upward without
removing walls. On 3,000 runs `Q` fails only on cycles whose right sweep reaches the right sea: the
LC1* there (`+2`, it creates the adjacent `00` pair that the next cycle's LC0 removes) and a visit
whose sweep crosses an all-`11` interior (`+1`). Linear programs over per-wall features (type, capped
gaps, first/last, side of `x`) were infeasible without the side of `x` and feasible with it
(`zz3`-style LP scratch, not kept); restricting to blocks and to corrections on the last block gave
the integer table above, which the exhaustive check then confirmed. Dead ends on the way: any
count-only `Q` (`W − #00-pairs` and variants fail at LC1 chains through `00 00 . . 00 00` near the
sea), `Q` at visits only (rises 10% of the time; `W` at visits never rises after the first, but `Q`'s
indicator does), the head-blind features (a lone `11` is `+` at a visit whose left sweep started
left of it and `−` otherwise).

**The cycle's shape** [ran, exhaustive to 15]. Let `j` be the number of walls the left sweep passes
(LB1 and LC1 *units*; both only ever apply to singleton blocks):

| type | `j` | turn | right sweep | `ΔΦ` seen |
| --- | --- | --- | --- | --- |
| A, retreat | ≥ 1 | LB0, LC0, LC1* | crosses nothing, R1 deletes the last unit's `00` (LB1's result, or LC1's skipped wall); `x' = q` or `q − 2`, `q` that unit | −14 … 0 (0 only after LC1*) |
| B, visit | ≥ 1 | the sea | the same (R1 deletes the old sea edge when LC1 skipped it, `x' = L + 1`) | −9 … −1 |
| C, advance | 0 | LB0, LC0, LC1* | crosses `U`'s leading `11` blocks into `P` as `00` blocks, deletes the first wall of `U`'s first `00` block, or reaches the right sea | −14 … 0 (0 only after LC0 or LC1*) |
| D, visit | 0 (`P` empty) | the sea | the same | −5 … −1 |

So the passed units of A and B move into `U` (the unit walls right of `x'`), the right sweep crosses
`11` blocks only in C and D, and those blocks keep their shape (`ω` of a `11` block in `U` equals `ω`
of the `00` block it becomes in `P`). That is where a hand proof would split [hand, not yet checked case by case]:
per-unit terms (an isolated LB1 unit goes from `ω = 4` to `2` in `U`, or is deleted; an LC1 unit's
result keeps `ω = 4`; a skipped `00` block loses its `P` bonus; merges, when a unit's result lands
beside the next block, are the cases to watch), the turn's local change, R1, and the two boundary
terms (`c` and the first-wall indicator).

**What is open.** (1) A hand proof of the one-cycle claim: a case split on the left sweep's units
(LB1 singletons, LC1 pairs with their skip), the turn, and the right sweep's crossed `11` blocks, with
`x` moving; the exhaustive check says the case table closes, not yet why each case does. (2) The
machine side for Lean: the left/right sweep lemmas over a block list (§15's table at the cell level),
the start-up (any configuration reaches an `Inv` cycle start, halts, or enters `N` within a few
steps), and the exit (an empty interior at a cycle start is in §13's `N`). With those, `reaches_all`
is a well-founded induction on `(Φ, σ)`.

## 17. T13: the one-cycle claim of §16, proved by hand (zigzags5 lane, 2026-12-29) [hand, ran]

Scripts `../docket4x2/zigzags5/` (cited as `zz5/`): `lib.py` (helpers over `zz4/measure.py`),
`handcheck.py` (Lemma 1, exact), `boundary.py` (Lemmas 2 and 3, per cycle type). Notation as in §16:
`w(b) = 2n + 2` for a block in `P` or of type `11`, `2n` for a `00` block in `U`; `Σ = Σ_b w(b)`;
`Φ = I + Σ + c(Λ)` with `I = [first interior wall is 00]`, `Λ` the last (rightmost) block.

**What a cycle does, in blocks** (from §15's event table, re-derived from the cells). The left sweep
passes `j ≥ 0` *units* `u_1, …, u_j` (P's top block each time), then turns at the current top `T` of
`P` (left neighbour `N`, a block or the sea) or at the sea.

- LB1: `T` a `11` singleton. Its wall moves one left as `00`; the sweep stands on that result.
- LC1: `T` a `00` singleton with left gap 3. Its wall moves one left as `11`; the sweep stands on the
  next wall, the right wall of the block `b'` beyond (or the sea edge), which is *jumped* and moves to
  `U`; the new top of `P` is `b'` minus that wall.
- The results are singleton blocks, pairwise apart, apart from `U` and from what stays in `P`.
- If `j ≥ 1`, the right sweep's R1 deletes the wall the sweep stands on (the last unit's `00`
  result, or its jumped wall); there is no wall between the turn's `s` and it. `x' =` that wall `+ 1`.
- If `j = 0`, the right sweep crosses `U`'s leading `11` blocks, each landing two cells left as a `00`
  block in `P'` (at least 4 from anything, so no merges), then deletes the left wall of `U`'s first `00`
  block, or, with no `00` in `U`, the right sea edge (`x' = H + 1`, `U' = ∅`).

Types: **A** `j ≥ 1`, interior turn; **B** `j ≥ 1`, sea turn (a visit); **C** `j = 0`, interior turn;
**D** `j = 0`, sea turn (`P = ∅`, a visit).

**Lemma 1 (Σ).** `ΔΣ = Σ_i δ(u_i) + δ_T + δ_R`, where

| term | value |
| --- | --- |
| `δ(u)`, `u` not last | −2 (LB1; LC1 with `b'` a singleton), 0 (LC1 with `b'` of ≥ 2 walls) |
| `δ(u)`, `u` last | −4 (LB1; LC1, `b'` a singleton), −2 (LC1, `b'` of ≥ 2 walls), 0 (LC1 onto the sea edge) |
| `δ_T`, LB0 / LC0 on `T` of `n` walls | `n ≥ 4`: −6; `n = 3`: −8; `n = 2`: −2 (gap `g ≥ 3`), −4 (`g = 2`, merges into `N`), −6 (`g = 2`, LB0, absorbed by the sea) |
| `δ_T`, LC1* (`T` a `00` singleton, gap `g ≥ 4`) | `g = 4`: −2 (`N` keeps ≥ 1 wall), −4 (`N` a singleton, deleted); `g = 5`: 0 (merges into `N`), −4 (absorbed); `g ≥ 6`: +2 |
| `δ_T`, sea turn | 0 |
| `δ_R` | −2 if `j = 0` and R1 deletes an interior wall, else 0 |

Proof: block bookkeeping, case by case (an LB1 unit turns a `P` singleton worth 4 into a `U` `00`
singleton worth 2, or deletes it if last; an LC1 unit turns `T` (4) and `b'`'s right wall into a `11`
(4) and a `00` (2) in `U`; crossed `11` blocks keep `2n + 2`). [ran: `zz5/handcheck.py 14 7`, exact on
all 47,526 cycles; the only `δ ≥ 0` events are LC1-not-last onto a big block, LC1 onto the sea, and
LC1* with `g ≥ 5`.]

**Lemma 2 (I).** `ΔI ≤ 1` always (`I ∈ {0, 1}`). In types A and C the first wall `F` moves only if the
turn touches it (`T = F` or `N = F`, or an absorption); when `δ_T ≥ 0` (LC1*, `g ≥ 5`, `N` a block) `F`
stays a `00` and stays first, so `ΔI = 0`. Type D: `ΔI = +1` if `F` is `11` (crossed, it becomes `00`),
`ΔI ≤ 0` if `F` is `00`. Type B: if the last unit is LC1 (onto the sea, or onto `F` a singleton) the
first wall becomes its `11` result, so `ΔI = −1`.

**Lemma 3 (c).**
- A, B with `U ≠ ∅`: `Δc = 0`. (`Λ ∈ U` is untouched; if `U` is a single block its left gap is `d + e ≥ 4`
  before and only grows.)
- A, B with `U = ∅` (`Λ = u_1`): `+2` if `u_1` is LB1 and `j ≥ 2`; `c(Λ') + 2 ≤ 2` if `u_1` is LB1 and
  `j = 1` (`Λ'` the rightmost block of `P'`); 0 if `u_1` is LC1 (its `11` result has left gap 2, or ≥ 5
  once the jumped wall is gone).
- C, D with R1 inside `U`: `Δc ≤ 0` (`Λ` keeps its class, loses a wall, or vanishes into a `P'` block
  with `c ≤ 0`; a `11` `Λ` whose `00` neighbour vanishes had `c = 0` and keeps it).
- C, D with the right sea and `U ≠ ∅` (all `11`): `Λ` is crossed and becomes a `P'` `00` block with the
  same `n` and left gap `≥ 3`; `Δc ≤ −2` in every case (`n ≥ 2`: −4; `n = 1`: `+2 → 0` at gap 3, `0 → −2`
  at gap ≥ 4).
[ran: `zz5/boundary.py 14 7`, every claim on every cycle.]

**Theorem.** From an `Inv` state, a cycle halts, or (A, C) `ΔΦ ≤ 0`, or (B, D) `ΔΦ ≤ −1`.

- C, R1 in `U`: `ΔΦ ≤ δ_T − 2 + ΔI`. `δ_T ≤ −2` gives `≤ −3`; `δ_T ∈ {0, 2}` has `ΔI = 0`, giving `≤ 0`.
- C, right sea, `U ≠ ∅`: `ΔΦ ≤ δ_T + ΔI − 2 ≤ 0` the same way.
- C, right sea, `U = ∅` (`Λ = T`), by the turn: LB0 `δ_T ≤ −2`, `c(T) = 0`, `ΔI ≤ 1`, `c(Λ') ≤ 0`: `≤ −1`.
  LC0 (`c(T) = −4`): `n ≥ 4`, `−6 + 4`; `n = 3`, `−8 + 4` (`T = F` was `00`, so `ΔI ≤ 0`); `n = 2`,
  `g ≥ 3`: `−2 + 2` (a `11` singleton is created, `c = −2`; `ΔI ≤ 0`); `n = 2`, `g = 2`: `−4 + 4`
  (merged into the `11` block `N`, `c = 0`). LC1* (`c(T) = −2`): `g = 4` and `N` keeps walls: `−2 + 2`;
  `N` deleted: `−4 + 0 + 1`; `g ≥ 6`: `+2 − 2` (the new pair has `c = −4`); `g = 5`: `0 − 2`, or the
  interior empties.
- D: R1 in `U`: `−2 + ΔI + 0 ≤ −1`. Right sea: `U` is all `11`, so `F` is `11`: `0 + 1 − 2 = −1`.
- A, `U ≠ ∅`: `ΔΦ ≤ δ(u_j) + δ_T + ΔI ≤ −2 + δ_T + ΔI ≤ 0` (the last unit of an A cycle is never
  LC1 onto the sea). `U = ∅`: with `u_1` LB1 and `j ≥ 2`, `δ(u_1) = −2` pays the `+2`; with `j = 1`,
  `ΔΦ = −2 + δ_T + ΔI + c(Λ')`, and `δ_T ∈ {0, 2}` makes `Λ'` a `P` `00` block of ≥ 2 walls (`c = −4`);
  with `u_1` LC1, `Δc = 0` and the `U ≠ ∅` bound holds.
- B, `U ≠ ∅`: last unit LB1, `≤ −4 + 1`; LC1, `≤ 0 − 1`. `U = ∅`: `j = 1` LB1 empties the interior;
  otherwise the `+2` (when `u_1` is LB1) is paid by `δ(u_1) = −2`, leaving `≤ δ(u_j) + ΔI ≤ −1`.

`σ` falls in every A and C cycle: at a fixed `L` each event lowers it (a wall at `p` is removed and
anything added lies left of `p` with total weight `< 2^p`: LB1, LC1 `2^p → 2^(p−1)`, LC1*
`2^p → 2^(p−3) + 2^(p−4)`, R2 `2^p → 2^(p−2)`, R1 and the turns' deletions `→ 0`), every A or C cycle has
a turn, and `L` only rises (absorption, which drops the absorbed walls and halves the rest). So
`(Φ, σ)` falls lexicographically every cycle until the interior is empty or the run halts. [hand]

The cycles where `Φ` stays put (`zz5/zero.py 13 6`, span 13): C with `U = ∅` and the right sea
(LC0 `n = 2`; LC1* `g = 4` with `N` keeping walls; LC1* `g ≥ 6`), C with LC1* `g ≥ 6` and `U` all `11`
or R1 in `U`, and A with LC1* `g ≥ 6` after one LB1. `L` is fixed in all of them, so the tiebreaker
only has to work at a fixed `L`.

**`Inv` is kept** [hand]: R1 deletes the wall at `x' − 1`; nothing lies at `x' − 2` (the turn region
ends at least 3 left of `s`, crossed blocks land at least 4 left of the R1 wall); the head reads 0 at
`x'`, so a wall there is `00`; the R1 wall was interior (or `H`, or the old sea edge after an LC1 jump),
so `x' ≥ L' + 3`. In cells `Inv` is just "B on a 0 with `1 0` to its left", which any right sweep after
one of the turns leaves.

**Exit** [hand]: `Φ = 0` exactly when the interior is empty, and then the tape is
`0* (1 0)^m 0 [B on 0] (1 0)^m' 0*`, row `B, 0` of §13's `N`.

So the wall model's termination is proved by hand; what remains is the Lean (§18).

## 18. T13 in Lean: the cycle split into per-event lemmas (zigzags5 lane, 2026-12-29) [hand, ran, lean]

Scripts `zz5/absm.py` (the cycle in the block coordinates the Lean uses), `zz5/absm_check.py` (agrees
with `zz4/wallmodel.py` on every exhaustive state), `zz5/exact.py` / `zz5/exact_exh.py` (the lemma
statements below, on random and on all small states).

**Coordinates.** A left-sweep state is `B` on a 0 with `(d, P, e, U)`: `P`'s first wall `d` cells
left of the head (`d − 1` alternating cells `1 0 1 …` between), `U`'s first wall `e` cells right
(`e` cells `1 0 …`), blocks `(n, g)` listed from the head outward, `g` the gap to the next block out
(or the sea). Block types are not stored: the type of a block is the parity of the gaps from it to
the sea (`ty`), so the cells are a function `enc` of the list and every list with `n ≥ 1`, `g ≥ 2` is
a tape. A right-sweep state is `D` on a 0 with `(τ, P, e, U)`. Cycle starts (`Inv`) are `d ≥ 3`.
In these coordinates every event of §15 is a small rewrite at the head: LB1
`(2, (1,g)::P, e, U) → (g−1, P, 0, (1,e+3)::U)`; LC1 `(1, (1,3)::(n,g)::P, e, U) →
(1, (n−1,g)::P, 0, (1,2)::(1,e+2)::U)` (or `(g, P, …)` when `n = 1`, or `(1, [], …)` onto the sea);
a crossing `(τ, P, 1, (n,h)::U) → (4, (n,τ−1)::P, h−2, U)`; R1 at `e = 0` deletes `U`'s first wall;
the turns are a table of fifteen cases.

A side finding: `zz4/measure.py`'s `heads` does not check that the head's cell is 0, so about a third
of the states in §16/§17's exhaustive counts are not tapes (the head reads a 1). The real states
were all included, so the checks stand; the counts are inflated.

**Per-event form of `Φ`** [ran, hand]. `Φ` itself is not monotone per event (§17), but the failures
are confined, and a second measure on right-sweep states closes the rest:

```
Ψ(τ, P, e, U) = I_D + ΣP + ΣU + c_D − 2·[U ≠ ∅]
  I_D = [P's last block is 00] if P ≠ ∅, else [U ≠ ∅]        (a 11 first wall will be crossed)
  c_D = c with the single-block left gap read as τ + e − 2     (where a crossed block lands)
```

With `J` = "`e` even or `d + e ≥ 4`" (true at cycle starts, and after any unit since then `e = 0`),
and `J_D` = "`e` even or `τ + e ≥ 5`":

| event | claim |
| --- | --- |
| unit (LB1 unless `P' = U = ∅`; LC1 not onto the sea) | `Φ' ≤ Φ`, `σ' < σ`, `J'` |
| interior turn | `Ψ(D) ≤ Φ`, `σ_D < σ`, `J_D` |
| sea turn | `Ψ(D) + 1 ≤ Φ` |
| crossing | `Ψ' ≤ Ψ`, `σ' < σ`, `J_D'` |
| R1 | `Φ(s') ≤ Ψ(D)`, `σ' ≤ σ_D`, `d' ≥ 4`, `J'` |
| LC1 onto the sea, with its sea turn and R1 | `Φ(s') < Φ` |
| LB1 with `P' = U = ∅` | the cycle empties the interior |

[ran: `zz5/exact.py 1 400000` and `zz5/exact_exh.py` (every `P`, `U` of at most two blocks, `n ≤ 4`,
`g ≤ 6`, `d, e ≤ 6`): no exception in 6.9 million instances.] So a cycle-level case analysis is not
needed in Lean: the left sweep is an induction over units carrying `Φ ≤ K`, `σ ≤ M`, the right sweep
an induction over crossings carrying `Ψ`, and the cycle ends lexicographically below `(K, M)`.
Why the two exceptions are terminal: both leave `P = ∅` with `d = 1`, so the sea turn is next.

**Why each claim holds** [hand]. Units: `Σ` falls by 2 (LB1, LC1 onto a singleton) or 0 (LC1 onto a
block of two or more walls); `I` moves only when the unit's source is the first wall and `P'` is
empty (LB1 then needs `U = ∅` too to rise, the excluded case); `c` changes only if `U = ∅` (the
unit's result becomes `Λ`: LB1 `−2 → 0`, paid by `Σ`; LC1 `0 → 0`) or `U` is one block (its left gap
grows, `J` keeps it off 3). Crossings keep `Σ`; `I_D` already counts the crossed first wall; reading
`c_D` at the landing gap makes a crossing into the last block exact (`+2 − 2`), and a crossing that
lands the last block in `P` pays its `−2·[U ≠ ∅]` with `c`'s drop (`n ≥ 2`: −4; `n = 1`: landing gap
`τ − 1 ≥ 4` gives −2, `τ = 4` gives `c_D = +2 → 0`). R1 deletes a wall (`−2`, prepaid in `Ψ`);
`I` and `c` only fall. Turns: the table of Lemma 1 (§17) with `I` and `c` recomputed at the turn; the
largest, LC1* with `g ≥ 6` (`+2`), is paid by `U ≠ ∅`'s `−2`, and with `U = ∅` its new `00` pair has
`c = −4`.

**In Lean** [lean]. `lean/Decidability/M4N2/Zigzags/T13.lean`, in `ZigzagsBatch`;
`decided : MachineDecidedBy (TM.ofCode 4 2 825667178) decider` on `[propext, Quot.sound]`, about
15 s to build. The pieces, in file order:

- `Bst`, `Dst` are the coordinates above as reachability statements about `B` on a 0 and `D`
  after a turn; `bst_passes` / `dst_passes` are the two-cell passes, and the `sim_*` lemmas are
  the events (four units, fifteen turns, the sea turn, halt, three R1 cases, the crossing), each a
  few macro steps on cells.
- `Φ`, `Ψ`, `σB`, `σD` as above. Every claim of the table is its own lemma: `phi_*`/`psi_*` by
  cases on the first two blocks of `P` and `U` and `omega` (`meas_tac`), `sig_*` as an equation
  `σ(after) + δ = σ(before)` normalised by `simp +arith`. Passes leave all four unchanged (they
  depend on `d + e`, `τ + e` only).
- `OkB`, `OkD`, `OkS` carry the budget `(K, M)` through a cycle, with a switch `Q` that turns the
  bookkeeping off. `rsw` is the right sweep, by induction on `|U|`; `lsw` the left sweep, by
  induction on `|P|` (`lsw1`, `lsw2` the case tables at `d = 1, 2`). The exits: an empty interior
  is in `N` for every `d, e` (`exit_N`), and LB1's terminal case reaches it in one more cycle
  (`term_lb1`).
- `cyc_main` is the lexicographic induction (outer on `Φ`, inner on `σ`), with `lsw` at `Q =
  False`. From an arbitrary configuration: `decode` writes any half-tape as alternating cells then
  blocks (up to blanks), so `B` on a 0 is some `Bst` with `wfB` but possibly not `J`; `lsw` at
  `Q = True`, with `cyc_all` for the cycle starts it reaches, takes it from there (`B0_any`). `D`
  anywhere is an induction on its right half: a pass, a bounce, a halt or `B` on a 0 (`D_any`).

Pitfalls met, on `#print axioms`: `omega` closing a goal that is not arithmetic (a contradiction
in the hypotheses) pulls in `Classical.choice`, as does `omega` given a negated conjunction (the
`else` branch of `if a ∧ b`); `exact (by omega : False).elim` and splitting `if a ∧ b` into nested
`if`s first (`ite_and'`) avoid both. `simp +arith` on an inequality goal does too, on an equation
it doesn't, hence the `sig_*` equations.


## 19. T14 by stripping 1000 blocks [Lean, decided]

`0LB---_0RC0LC_1LA0RD_0RB1RD`, code 830913555, has the drifting
bouncer of family 3 in [4x2-triage.md](4x2-triage.md). The proof
in `Decidability/M4N2/Zigzags/T14/` follows the visits to B on
blank tape at the right end. Words on the left are nearest first.

**Two scans.** T(w) starts in B on a 1 with left word w, and returns
in B with left word 0T(w). U(w) starts in A on a 0 with left word w
and a 1 waiting on the right, and returns in D with left word U(w).
In both cases the remaining right word is arbitrary.

```
T(1w)  = 0w           U(0w) = 1U(w)
T(00w) = U(w)         U(1w) = 000T(w)
```

The other cases halt or reach A on 0 with empty left half, a
left-moving glider. Every call uses a shorter word. T preserves
length and U adds two cells.

**The visits.** From B on blank with left word w the next such
visit has left word 0U(w), if the scan returns. A word beginning
with 0 gives one beginning with 01, which in turn gives one beginning
with 01000. From 01000x the next visit has word 01000H(x), with
H(x) = 1U(x). In particular H(1000x) = 1000H(x), so all the leading
1000 blocks of x can be carried through any number of visits.

After ignoring those blocks, one or two visits add another block
and make the following change to the remaining word, if successful.

```
1w             → T(w)                 one visit
0^(k+1) 1w     → 0 1^k 000 T(w)       two visits, k ≥ 0
```

**The marker.** The second rule gives the two steps

```
01111w → 0000011w → 01111 0000w.
```

Thus four visits add two 1000 blocks before 01111 and four zeros
after it, for any suffix w. This proves nonhalting on the entire
family. It includes the eventual behavior from the two span-8
starts `A:1111000[0]` and `A:110110[0]0` of the triage.

To see why these stopping cases suffice, a run of at least five
zeros before the first 1 leads to 01111. A word starting 011
leads to five zeros. That handles a run of at least four zeros,
which gives 011. Now 01 gives four zeros, so every initial zero
is covered. A word with no 1 reaches the left glider. The only
remaining case is 1w, and T(w) is strictly shorter than 1w.

Induction on the unprocessed right half covers arbitrary starts
in B, C and D. From A the machine halts or goes to B. Build with
`cd lean && lake build ZigzagsBatch`. The decider and correctness
theorem depend only on `propext` and `Quot.sound`.
