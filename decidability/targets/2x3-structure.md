# The `(2, 3)` class by structure

A case split of the 2-state 3-symbol machines by what their tables look like,
with one argument per case, aimed at a proof of decidability that a person can
read. Each case carries one of four marks:

- **Lean**: a theorem in `lean/`, checked by the kernel.
- **hand**: proved in this note.
- **numerical**: checked by running programs, over the range stated.
- **conjecture**: expected, not shown.

The split is not finished. Seven arguments cover 215,856 of the 230,599
machines that have a halting instruction, and six of them, which cover
214,679, are theorems in Lean; the seventh, C6, shows only that a decider
exists. The last case is a residue of 14,743
machines for which this note has no argument, listed in
[`../structure/residue.txt`](../structure/residue.txt). That is far from a
short list of exceptions, and the section on the residue says what is known
about it.

## The tree

Machines are counted up to renaming the states, swapping the two non-blank
symbols, and reflection (`utmost enum 2 3`). A machine goes to the first case
whose condition it meets. Every condition is unchanged by the three
symmetries, so the counts do not depend on the choice of representative.

| Case | Condition | Orbits | Why halting is decidable | Mark |
|---|---|---:|---|---|
| C0 | no halting instruction | 374,400 | it never halts | Lean |
| C1 | never two left moves in a row, or never two right moves in a row | 74,376 | the head stays within one cell of the furthest cell reached | Lean |
| C2 | one state cannot reach the other | 65,095 | two one-state machines, one after the other | Lean |
| C3 | one-cell test | 22,171 | every boundary is crossed a bounded number of times | Lean |
| C4 | turns happen only on first visits | 11,859 | at most `k + 1` turns on a tape with `k` non-blank cells | Lean |
| C5 | both blank seas absorb | 1,668 | the head never comes back from the blank tape | Lean |
| C6 | the direction of a move decides the next state | 1,177 | each blank sea answers by counting, as for one state | hand, existence only |
| C7 | window test, radius 1 to 4 | 39,510 | as C3 | Lean, with a test the kernel runs for each machine |
| C8 | none of the above | 14,743 | no argument here | numerical; 6 of them Lean |

C1 to C7 sum to 215,856 and all eight to 230,599. The conditions of C1 to C6
are read off the transition table and cover 176,346 machines (76.5% of those
with a halting instruction). C7 adds 39,510 (to 93.6%) and is of a different
kind: the argument is one lemma, but whether a machine satisfies its hypothesis
is settled by a small graph computation for that machine. C7 by radius: 23,963
at radius 1, then 14,251, 1,231 and 65.

Order matters only for the counts. Of the 65,095 machines of C2, 54,497 also
meet one of C3 to C7.

## Words used

An *instruction* is a pair (state, symbol read) with what the machine does on
it: halt, or write a symbol, move left or right, and go to a state. For a
direction `d`:

- `Tgt(d)` is the set of states that instructions moving in direction `d` lead
  to. After a move in direction `d` the machine is in a state of `Tgt(d)`.
- `Src(d)` is the set of states that have an instruction moving in direction `d`.
- `W(d)` is the set of symbols written by instructions moving in direction `d`.

The *hull* of a start configuration is the shortest interval of cells holding
every non-blank cell and the head; `h` is its length. The two *seas* are the
blank cells to its left and to its right. A *boundary* is the line between two
neighbouring cells, and the head *crosses* it when it moves from one to the
other. `m` is the number of states and `n` the number of symbols; the
arguments of C1, C3, C4, C5, C7 and the lemma below hold for every `m` and `n`,
and the counts are for `m = 2`, `n = 3`.

Each condition is stated for one direction. The mirror image holds by
reflection (`Utmost.haltsFrom_reflect`).

## C0. No halting instruction (374,400, Lean)

`Utmost.not_halts_of_no_halt_trans`.

## C1. Never two moves the same way in a row (74,376, Lean)

**Condition.** `Tgt(L)` and `Src(L)` are disjoint: no instruction that moves
left leads to a state that has an instruction moving left. Or the same for
right. Machines whose moves all go one way are the special case where one of
the two sets is empty (17,886 of the 74,376).

**Argument.** After a move left the next step moves right or halts. So if the
head is at the rightmost cell it has reached, cell `x`, the only cells it can
touch before reaching `x + 1` are `x - 1` and `x`. What it does there depends
on the state and those two symbols, which is `m·n²` possibilities: within
`m·n²` trips to `x - 1` and back it has halted, has moved on to `x + 1`, or is
in a loop for ever. When it moves on, all that the future needs from the past
is the state and the symbol left at `x`. The decider follows the head cell by
cell across the tape to the right of the start. Beyond the hull every new cell
is blank, so the pair (state, symbol behind the head) determines the next pair,
and after `m·n` blank cells without halting the pairs repeat and the head runs
right for ever. Halting time is linear in the length of the tape.

**Lean.** `lean/Utmost/Frontier.lean`, for every `m` and `n`:

```lean
def NoTwoLeft (M : TM m n) : Prop :=
  ∀ q s w p, M.trans q s = .step w .L p → ∀ s' w' p', M.trans p s' ≠ .step w' .L p'

theorem Frontier.machineDecidedBy (M : TM m n) (H : NoTwoLeft M) :
    MachineDecidedBy M (Frontier.decide M)

theorem Frontier.machineDecidedBy_either (M : TM m n)
    (h : (noTwoLeftB M || noTwoLeftB M.reflect) = true) :
    MachineDecidedBy M (Frontier.decideEither M)
```

`noTwoLeftB` is the computable test and `noTwoLeft_of_check` its soundness.
`#print axioms`: the two theorems use `propext` and `Quot.sound`; `decide` and
`decideEither` use `propext` only. `lean/Decidability/FrontierSamples.lean`
runs the decider in the kernel on `1LB0LB---_2RA2RB1RA`: the test, a start that
halts after 33 steps, and the blank tape, on which it never halts.

What is not in Lean: that exactly 74,376 orbit representatives pass the test.
That count is from `cases.py`.

## C2. One state cannot reach the other (65,095, Lean)

**Condition.** Not strongly connected: no instruction of `B` leads to `A`, or
none of `A` leads to `B`. Say `B` is never left.

**From `B`.** The machine is a one-state machine from then on.
`OneState.decide_restrict` (`lean/Decidability/OneState.lean`, argument in
[`../one-state.md`](../one-state.md)) decides it.

**From `A`.** Let `M_A` be the one-state machine that does what `M` does in
`A`, except that it halts where `M` would go to `B`. While `M` is in `A` the
two machines make the same steps. If `M_A` never halts, `M` stays in `A` for
ever and never halts. If `M_A` halts, it does so on a tape `t'` that `M`
reaches in state `A` with the head on the same cell. There `M` either halts,
or takes the step into `B`, and from the configuration after that step the
first half decides. The decider runs `M_A` until it halts, which it may do
only after the one-state decider has said it will, so the search ends.

**Lean.** `lean/Decidability/NeverLeft.lean`:

```lean
theorem NeverLeft.decideBefore_spec (M : TM m n) (q p : Fin m)
    (hp : ∀ s w d q', M.trans p s = .step w d q' → q' = p)
    (hq : ∀ s w d q', M.trans q s = .step w d q' → q' = q ∨ q' = p) (t : Tape n) :
    decideBefore M q p t = true ↔ HaltsFrom M q t

theorem NeverLeft.machineDecidedBy (M : TM 2 n)
    (h : (neverLeftB M 0 || neverLeftB M 1) = true) :
    MachineDecidedBy M (NeverLeft.decide M)
```

The first is for any number of states: `p` is never left and the instructions
of `q` lead to `q` or `p`. The second is the case of two states, with
`neverLeftB` the computable test.

One point about the decider needs a decision by whoever uses it for a cell.
`#print axioms NeverLeft.decide` lists `Classical.choice`. The search for the
tape on which the run in `A` ends (`endTape`) has no bound on its length, so
it is defined by recursion on a proof that the run halts, and that proof cites
`OneState.decidedBy`, which uses `Classical.choice` in several lemmas. The
axiom is inside a proof and nothing executed depends on it: the definition is
not `noncomputable`, and `#eval` runs it (it agrees with simulation on 240
random starts over four machines of C2). But the term does mention it, and
`decidability/README.md` asks for a decider whose term does not. Two ways to
remove it: make the half of `OneState.decidedBy` that says "the decider
answers `true` only if the machine halts" free of choice, or bound the halting
time of a one-state machine by a computable function and search with fuel.
`#print axioms NeverLeft.machineDecidedBy`: `propext`, `Classical.choice`,
`Quot.sound`.

So the guess that such a machine is in effect a one-state machine holds: it
is two of them in a row.

## The crossing lemma (Lean)

**Lemma.** Suppose there is a number `C` such that in every halting
computation of `M` every boundary is crossed at most `C` times. Let
`N = m + m² + … + m^C`. Then a halting computation never takes the head more
than `N` cells beyond the hull on either side, and it lasts at most
`C·(h + 2N) + 1` steps. So halting is decidable for `M`: run it that long.

It is enough to bound the crossings in one direction. Crossings of a boundary
alternate in direction, so at most `C'` leftward crossings means at most
`2C' + 1` in all.

**Proof.** This is the crossing-sequence argument for one-tape machines,
which goes back to Hennie (1965); the attribution is from memory and no paper
was consulted. The *crossing sequence* of a boundary is the list of states the
machine is in just after each crossing of it, in order. Take a boundary `β` in
the right sea. The head starts to its left, so crossings of `β` go right, left,
right, and so on. What happens to the left of `β` is determined by the start
configuration and the states in which the head comes back across `β` (the even
entries); it produces the odd entries. What happens to the right of `β`
depends on the odd entries alone, because the tape there starts blank, and it
produces the even entries.

Suppose a halting computation takes the head to cell `b + N + 1`, where `b` is
the right end of the hull. The `N + 1` boundaries between `b` and `b + N + 1`
are each crossed, at most `C` times, and there are only `N` sequences of
between one and `C` states. So two of them, `β` to the left of `β'`, have the
same crossing sequence. The head does not end between them: it ends to the
right of a boundary exactly when it has crossed it an odd number of times, and
the two sequences have the same length. Now cut out the cells between `β` and
`β'`. The left side of `β` and the right side of `β'` fit together, since each
receives exactly the states it received before, and they make up a halting
computation. Its start configuration is the one we began with, because the
cells cut out were blank and blank cells remain beyond. But its head goes less
far right than before. A machine has one computation from a configuration, so
this is a contradiction.

The same holds on the left. So the head stays within `h + 2N` cells, which
have fewer than `h + 2N` boundaries between them and one at each end that is
never crossed; every step but the last crosses one, each at most `C` times. ∎

**Lean.** `lean/Utmost/Crossing.lean`, for every `m` and `n`, on the positioned
model of `lean/Utmost/Position.lean` (a state, a head position in `Int`, and a
function from `Int` to symbols; `HaltsAt M c T` says that the run from `c`
first reaches a halting instruction after `T` steps):

```lean
def Crossing.Bounded (M : TM m n) (C : Nat) : Prop :=
  ∀ (c : PConf m n) (T : Nat), HaltsAt M c T → ∀ β : Int, (cross M c β T).length ≤ C

def Crossing.decide (C : Nat) (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  (run M (fuel m C t) (.running q t)).isHalted

theorem Crossing.machineDecidedBy (M : TM m n) (C : Nat) (h : Bounded M C) :
    MachineDecidedBy M (Crossing.decide C M)

theorem Crossing.bounded_of_lcross (M : TM m n) (B : Nat)
    (h : ∀ c T, HaltsAt M c T → ∀ β : Int, lcross M c β T ≤ B) : Bounded M (2 * B + 1)
```

`cross M c β T` is the crossing sequence of the boundary between cells `β` and
`β + 1` over the first `T` steps and `lcross` counts its leftward crossings.
`fuel m C t` is `(h + 2·(m + 1)^C)·C + 1` for a tape whose two sides have `h`
cells in all: the head stays within `(m + 1)^C` cells of the tape as given
(`range_right`, `range_left`), a cruder count of the sequences than `N` above.

The proof does not cut the tape. Take two boundaries `β < β'` in the right sea
with the same crossing sequence. Every moment at which the head is right of
`β` is matched to a moment at which it is right of `β'`, in the same state, at
the same distance, over the same symbols (`matched_all`, by induction on time,
using only that the tape right of `β` repeats with period `β' - β`, which a
blank sea does). So the head spends at least as long right of `β'` as right of
`β`. But right of `β'` is right of `β`, and a head that visits a cell between
them is right of `β` and not of `β'` at that moment. The two counts
contradict each other (`pump`). This needs no second computation and no
statement about what a cut tape would do. `#print axioms`: the theorems use
`propext`, `Classical.choice` and `Quot.sound`; `Crossing.decide` uses none.

## C3. The one-cell test (22,171, Lean)

**Condition.** Draw an arrow from instruction `e` to instruction `e'` when
`e'` reads the symbol `e` writes and the state of `e'` is in `Tgt(d')`, where
`d'` is the direction opposite to the one `e` moves in. The test for left
passes when no instruction that moves left lies on a cycle of this graph. C3
is: the test passes for left or for right.

**Argument.** Take one cell and the instructions executed on its successive
visits. After `e` the head leaves the cell on one side and can only come back
from that side, by a move in the opposite direction, so in a state of
`Tgt(d')`; and it reads what `e` wrote. So the instructions executed at a cell
form a path in the graph. An instruction that is on no cycle occurs at most
once on a path. If the test for left passes, each cell is left leftward at
most once per left-moving instruction, so every boundary is crossed leftward
at most 5 times, in every computation. The crossing lemma applies with
`C = 11`.

**Lean.** `Window.cell` in `lean/Utmost/Window.lean`: the window test of C7
with a window of one cell, the cell right of the boundary. A node is then a
state and a symbol, which is an instruction, the head always leaves, and the
nodes it can come back to are the arrows above. See C7 for the statement. The
bound it proves is `m·n + 1 = 7` leftward crossings, so `C = 15`.

The Lean test and `cell_test` of `cases.py` are different programs. Compiled,
the Lean test gives the same answer as `cell_test` on all 230,599
representatives, in each direction. That comparison is a native run and is not
a theorem; that exactly 22,171 representatives are in C3 is from `cases.py`.

## C4. Turns only on first visits (11,859, Lean)

**Condition.** No instruction (state `q`, symbol `s`) that moves left has both
`q` in `Tgt(R)` and `s` in `W(L) ∪ {0}`. Or the mirror image.

**Argument.** Call a step that moves left right after a step that moved right
a *turn*. At a turn the machine is in a state of `Tgt(R)` at some cell `x`,
reads `s`, and moves left, so by the condition `s` is not blank and was not
written by an instruction moving left. Suppose `x` had been visited before.
Then `s` was written on the last visit, by an instruction that moved right,
and the head left `x` to the right. It has now arrived at `x` by a move right,
that is from `x - 1`, and it cannot have got from `x + 1` to `x - 1` without
visiting `x` in between. So `x` is visited for the first time, and `s` is its
original symbol, which is not blank.

Hence a tape with `k` non-blank cells allows at most `k` turns. The head's
path is then at most `k + 1` stretches of left moves and `k + 2` of right
moves. A stretch that goes past every cell visited so far and past the hull
reads only blanks, so within `m` further cells it ends, or it has repeated a
state and never ends. So a halting computation stays within `m·(2k + 3)` cells
of the hull, and each stretch is at most `h + 2m·(2k + 3)` long: the time is
at most `(2k + 3)·(h + 2m·(2k + 3)) + 1`, quadratic in the length of the tape.
The decider runs the machine that long.

**Lean.** `lean/Utmost/FirstVisit.lean`, for every `m` and `n`:

```lean
def FirstVisit.Fresh (M : TM m n) : Prop :=
  ∀ q s w p, M.trans q s = .step w .L p → leadsR M q = true →
    s ≠ blank n ∧ writesL M s = false

theorem FirstVisit.lcross_le {M : TM m n} (H : Fresh M) (c : PConf m n) (k : Nat)
    (hE : ∀ x, c.p + k < x → c.f x = blank n) (β : Int) (t : Nat) :
    lcross M c β t ≤ k + 1

theorem FirstVisit.machineDecidedBy (M : TM m n)
    (h : (freshB M || freshB M.reflect) = true) : MachineDecidedBy M (FirstVisit.decide M)

def FirstVisit.family : Family m n
```

The first paragraph of the argument is proved as stated, in a form that needs
no notion of a visited cell: cells right of the head and not beyond the
rightmost cell reached hold a symbol written by a move left (`written`), and
cells beyond it hold what the tape started with (`untouched`). Both are
one-step invariants. The second paragraph is not proved. Lean gets the
decider another way: between two leftward crossings of a boundary there is a
turn, so on a tape with `k` cells right of the head every boundary is crossed
leftward at most `k + 1` times (`lcross_le`), and the crossing lemma holds
with a bound that depends on the tape (`Crossing.machineDecidedBy_on`). The
decider that comes out runs for a number of steps exponential in the length
of the tape. That the time is really quadratic is the hand argument above and
is not in Lean.

`#print axioms`: `freshB` and `FirstVisit.decide` use `propext`; the theorems
use `propext`, `Classical.choice` and `Quot.sound`. Compiled, `freshB` gives
the same answer as `first_visit_test` of `cases.py` on all 230,599
representatives, in each direction.

## C5. Both seas absorb (1,668, Lean)

**Condition.** A state `q` is *absorbed* to the right when, started on blank
tape moving right, it never turns back: following `q` on blanks, it halts, or
it moves right again and again until a state repeats. The right sea absorbs
when every state of `Tgt(R)` is absorbed to the right; likewise the left with
`Tgt(L)`. C5 is: both absorb.

**Argument.** The first time the head leaves the hull, say to the right, it
is in a state of `Tgt(R)` on cells that have never been visited. It halts
within `m` steps or runs right for ever. Before that the head is inside the
hull, where there are `m·h·n^h` configurations, so it has left, halted or
looped within that many steps. Bounded space: the decider runs the machine for
`m·h·n^h + m` steps.

**Lean.** `lean/Utmost/Absorb.lean`, for every `m` and `n`, with the argument
and the bound as above (`h` is `width t`, the head and the two lists of the
tape as given, which contains the hull):

```lean
def Absorb.Soaks (M : TM m n) : Prop :=
  ∀ q s w p, M.trans q s = .step w .R p → soak M m p = true

theorem Absorb.time_lt {M : TM m n} (hR : Soaks M) (hL : Soaks M.reflect) (q : Fin m)
    (t : Tape n) {T : Nat} (hT : HaltsAt M (PConf.ofTape q 0 t) T) :
    T < m * width t * n ^ width t + m

theorem Absorb.machineDecidedBy (M : TM m n) (h : (soaksB M && soaksB M.reflect) = true) :
    MachineDecidedBy M (Absorb.decide M)

def Absorb.family : Family m n
```

`soak M m p` follows `p` over blanks for `m` steps and fails if it moves left.
`#print axioms`: `soaksB` uses `propext`, `Absorb.decide` none, the theorems
`propext`, `Classical.choice` and `Quot.sound`. Compiled, `soaksB M` and
`soaksB M.reflect` give the same answers as `sea_absorbing` of `cases.py` for
right and left on all 230,599 representatives.
`lean/Decidability/StructureSamples.lean` runs this test and the one of C4 in
the kernel on one machine each, and this decider on a start that halts and on
the blank tape.

## C6. The direction of a move decides the next state (1,177, hand, existence only)

**Condition.** `Tgt(L)` and `Tgt(R)` each have exactly one state. (If it is
the same state for both, the machine is in C2.)

**Argument.** Every entry into the right sea is by a move right from the last
cell of the hull, so in the one state of `Tgt(R)`, and every return from it is
by a move left, so in the one state of `Tgt(L)`. What the sea does on its
`j`-th entry depends only on what the first `j - 1` entries left in it. By
induction on `j` that does not depend on the input at all: for the machine
there is a number `J_R`, possibly infinite, such that the right sea hands the
head back on entries `1` to `J_R - 1`, and on entry `J_R` either halts or keeps
the head for ever without halting. The same holds on the left with `J_L`.

So the machine on a hull of length `h` is a finite system: the contents of the
hull, the position and state of the head, and the two entry counts, each
capped at its `J` when that is finite and ignored when it is not. The decider
steps this system, answering each entry into a sea from the constants, until
it halts, a sea keeps the head, or a state of the system repeats.

**What this does and does not give.** It proves that each such machine has a
decider. It does not compute `J_L`, `J_R` and the two outcomes, so it is not a
decider one can write down, and it could not go into Lean as it stands.

**Conjecture.** The constants are computed by the one-state calculus of
[`../one-state.md`](../one-state.md). A machine of C6 is a one-state machine
whose instruction depends on the symbol and on the side the head arrives from,
and the side a cell is next entered from is the side it was last left on. So
a cell's walk runs over pairs (symbol, side) in place of symbols, and
half-tapes still answer by counting. I expect `OneState` to generalise with
that change and did not carry it out.

Machines of C6 can take exponentially long to halt; see the counters below.

## C7. The window test (39,510, Lean)

**Condition, for radius `K`.** Take a window of `2K` cells, `K` on each side
of one boundary. A node is (contents of the window, head position in it,
state): `2·2K·3^(2K)` nodes, 36 for `K = 1` and 104,976 for `K = 4`. From a
node the machine takes one step. If the head stays inside, that is an *inner*
edge, and it is marked when it crosses the central boundary. If the head
leaves, the window keeps its contents until the head comes back, which can
only be from the side it left on and by a move toward the window: the node
gets an *outer* edge to each node with those contents, the head on the end
cell, and a state of `Tgt` for that move. The test for left passes when no
strongly connected component contains both a leftward central crossing and an
outer edge. C7 is: for some `K` from 1 to 4 the test passes for left or for
right.

**Argument.** Fix a boundary of the tape and look at the computation only
while the head is within `K` cells of it. Those moments trace a path in the
graph. A path meets each component once, in one stretch. In a component with
no leftward central crossing there are none to count. In a component with one
there are no outer edges, so while the path is in it the head stays in the
window and every step is determined; if the path stays longer than the
component has nodes it repeats a node and the machine loops for ever. So in a
halting computation the path makes at most one leftward central crossing per
node, plus one per passage between components: fewer than `2·2·2K·3^(2K)` in
all. The crossing lemma applies.

**What is computed.** Whether the test passes, for each machine, by
`../structure/crossing.c`. The lemma is general; the hypothesis is not a
property one reads off a table, and nobody has looked at 39,510 graphs. A
second implementation of the test in `cases.py` agrees with `crossing.c` on
all 55,430 machines that reached the test at radius 1 before C6 was added, and
on a sample of 200 at radius 2.

**Lean.** `lean/Utmost/Window.lean`, for every `m` and `n` and a window of `a`
cells left of the boundary and `b + 1` right of it:

```lean
def Window.winTest (M : TM m n) (a b : Nat) : Bool

theorem Window.bounded_of_winTest (M : TM m n) (a b : Nat) (h : winTest M a b = true) :
    Crossing.Bounded M (2 * labBound m n a b + 1)        -- labBound = m·n^(a+b+1) + 1

theorem Window.machineDecidedBy (a b : Nat) (M : TM m n)
    (h : (winTest M a b || winTest M.reflect a b) = true) :
    MachineDecidedBy M (Window.decide a b M)

def Window.family (a b : Nat) : Family m n
def Window.cell : Family m n := family 0 0               -- C3
def Window.radius (K : Nat) : Family m n := family K (K - 1)
```

The test does not compute components. What is proved is about *labels*: a
number for each node, `0` for a node from which the head never leaves the
window, and otherwise at most `labBound` and never smaller than the label of a
node one step on (in the window or by coming back), and larger by one if that
step crossed the boundary leftward. `Window.check` tests this at every node,
and `Window.bounded` shows that labels passing the check bound the leftward
crossings of every boundary in every halting run by `labBound`: the label plus
the crossings made so far never grows. Nothing is assumed about where the
labels come from. `winTest` computes them (follow each node to where the head
leaves, and fill a table for the nodes of re-entry by repeated passes) and
then runs the check; no statement is proved about that computation and none is
needed. Labels exist exactly when no component has both a leftward crossing
and an outer edge, so the test is the one above.

`#print axioms`: `winTest` and `Window.decide` use `propext`; the theorems
use `propext`, `Classical.choice` and `Quot.sound`.
`lean/Decidability/WindowSamples.lean` runs the test in the kernel on one
machine for each of the one-cell window, radius 1 and radius 2.

What is not in Lean: the counts, and that the Lean test passes exactly the
machines `crossing.c` passes. It cannot pass more, since labels that pass the
check exist only when no component is bad. It could pass fewer: the search
gives up when a label would exceed `8·(a + b + 1) + 8` (`Window.labCap`; the
largest label met at radius 3 was 13). Compiled, it gives the same answer as
`crossing.c` in each direction

- at radius 1, on all 230,599 representatives;
- at radius 2, on all 54,253 that reach C7 (38,214 pass, which is
  23,963 + 14,251);
- at radius 3, on the 1,231 that pass there and not at radius 2, and on 1,500
  of the 14,808 that fail;
- at radius 4, on the 65 that pass and on 40 of the 14,743 that fail.

So no machine is known to be lost. In the kernel, on a machine given by its
code (`TM.ofCode`), the test takes about 10 ms for the one-cell window, 60 ms
at radius 1, 1 s at radius 2 and 15 s at radius 3. The decider is
`Crossing.decide` with `C = 2·labBound + 1`, a bound far too large to run for
any but the one-cell window; it is a decider in the sense the definition asks
for and no more.

Larger radii add little: 65 machines at radius 4. Many machines of C8 do have
boundedly many crossings in every halting computation but no window shows it,
because an outer edge allows the head to come back in a state it never
actually comes back in.

## C8. The residue (14,743)

[`../structure/residue.txt`](../structure/residue.txt) lists one
representative of each orbit. In all of them each state can reach the other,
and two moves in a row are possible to the left and to the right.

| Halting instructions | Moves in the rarer direction | Seas that absorb | Orbits |
|---:|---:|---:|---:|
| 1 | 1 (4 the other way) | one | 2,042 |
| 1 | 2 (3 the other way) | none | 4,298 |
| 1 | 2 (3 the other way) | one | 7,886 |
| 2 | 1 (3 the other way) | one | 186 |
| 2 | 2 (2 the other way) | none | 108 |
| 2 | 2 (2 the other way) | one | 220 |
| 3 | 1 (2 the other way) | one | 3 |

**What is known about them.**

- **Lean**, six machines: `1LA0RA1LB_2RA0RB---`, `---0LA1RB_2RB1LA0LB`,
  `1LB---2RA_1RA2LB1RB`, `1LA1RB---_1LB2LA0RB`, `1LA---2RB_1LB2LA0RB`,
  `1LA0RB1LB_2RA0RA---` are decided in `lean/Decidability/M2N3Slow.lean`, each
  by a closed regular set and a rank.
- **Numerical**, all of them: the survey ([`../survey.md`](../survey.md))
  found every start configuration up to span 8 to halt or to be caught by a
  non-halting certificate. That is evidence, not a proof.
- **Numerical**, one more: `utmost rank 0LA1RB1RA_2LA---0RB` finds a closed set
  and a rank for the counter below in 1.4 s.

**The residue contains counters, and the six are not all of them (hand).**
Take `0LA1RB1RA_2LA---0RB`:

```
A: 0 → 0 L A    1 → 1 R B    2 → 1 R A
B: 0 → 2 L A    1 → halt     2 → 0 R B
```

Start in `B` on the first of `k + 1` blanks that have a `1` on each side. The
blanks and `2`s to the right of the left `1` are the digits of a binary
number, lowest digit first, `2` for one. `B` adds one: it turns `2`s to `0`s
moving right until it meets a `0`, makes it `2`, and hands over to `A`. `A`
walks left over the `0`s just made to the left `1`, which sends it back as
`B` on the lowest digit. An addition that carries over `t` digits takes
`2t + 2` steps, and `t` runs over the number of times 2 divides
`1, 2, …, 2^(k+1) - 1`, which sum to `2^(k+1) - k - 2`. When all `k + 1`
digits are `2`, `B` runs over them and halts on the right `1`, in `k + 2`
steps. Total: `2^(k+3) - k - 4` steps, on a tape of `k + 3` cells. A simulation
agrees for `k = 0, …, 13` (4, 11, 26, 57, …, 65,519).

`A` never reads a `2` in these runs, so the same count holds for all 13
machines `0LA1RB???_2LA---0RB`. They lie in 13 different orbits: 7 in C6 and
6 in C8.

So the six machines of `M2N3Slow.lean` are not the machines with exponential
halting times. They are the ones whose halting times passed the survey's cap
of 4,000 steps at span 8; from this start the counter needs 247 steps there. How many
machines of C8 are exponential is not known here.

**What separates the slow machines.** By table, nothing that I found beyond
this tree. Every argument of C1, C3, C4 and C7 gives a halting time linear or
quadratic in the length of the tape, so an exponential machine fails all of
them; C2, C5 and C6 allow exponential times. All seven exponential machines
named above have one halting instruction and exactly two instructions in the
rarer direction. In five of them those two lead to the same state; in the
other two (`1LA0RA1LB_2RA0RB---` and `1LA0RB1LB_2RA0RA---`) they belong to the
same state. Neither property is rare: of the 12,184 machines of C8 with one
halting instruction and two instructions in the rarer direction, 4,238 have
the first and 4,946 the second. The counter above shows what such
a machine needs: a state that resets a digit and moves on, sets a digit and
turns; another that walks back over reset digits; and a third symbol to turn
it round. That takes four instructions and all three symbols, and leaves one
instruction free.

**What an argument for the residue would need (conjecture).** The machines of
C8 that I traced on random tapes are of two kinds: those that halt or fall
into a loop or a steady drift within a few dozen steps, where the window test
fails only for the reason given under C7; and sweepers, whose head goes back
and forth over a growing or shrinking stretch (bouncers, eroders, counters).
For the first kind a sharper account of which states the head can come back
in should do. For the second I know of no argument short of a closed set and
a rank for each machine, which is what `utmost rank` produces and what this
note set out to avoid. A count of the two kinds was not made.

## As rows of a class table

`lean/Utmost/Cell.lean` proves a class from a table in which every machine
code passes a boolean row check: no halting instruction, or a symmetry lowers
the code, or a closed set and a rank pass their checks. A structural theorem
fits the same mould when it is stated as a test on the table and a decider
that is right for every machine passing the test. `lean/Utmost/Family.lean`
is that statement:

```lean
structure Family (m n : Nat) [NeZero n] where
  test : TM m n → Bool
  decide : TM m n → Fin m → Tape n → Bool
  sound : ∀ M, test M = true → MachineDecidedBy M (decide M)
```

`Family.or` joins two families into one. `Frontier.family : Family m n` is C1
and `NeverLeft.family : Family 2 n` is C2, so
`Frontier.family.or NeverLeft.family` is one test and one decider for 139,471
of the 230,599 rows of `(2, 3)` that would otherwise need a certificate.

What `Cell` needs in order to use one, which I did not change since the file
is another line of work: `rowOK` gets a fourth alternative
`F.test (TM.ofCode m n c)`; `decideFuel`, where no symmetry lowers the code,
asks `F.test M` before it looks for a certificate and answers `F.decide M q t`;
and the proof of that branch is `F.sound M`. The tests are a few dozen table
lookups, so a row that passes by a family costs the kernel almost nothing next
to a closed set and a rank. The decider of a family is never evaluated by the
kernel, only its test.

Two things to check before relying on this. Whether the machines for which
the certificate search finds no closed set lie in C1 or C2 is not known here;
the list of them was not available to me. And `NeverLeft.decide` mentions
`Classical.choice` (see C2), which a class decider built from it would
inherit.

C3, C4, C5 and C7 are families as well: `Window.cell`, `FirstVisit.family`,
`Absorb.family` and `Window.radius K`, 75,208 more rows. The tests of C3, C4
and C5 cost the kernel milliseconds a machine. That of C7 costs about 60 ms at
radius 1, 1 s at radius 2 and 15 s at radius 3, so the 15,547 machines beyond
radius 1 are hours of kernel time in all. A window test that fails costs more
than one that passes, so a row does better to name the window it passes by
than to try them in turn.

## Three starting guesses, and what became of them

1. *Count directions; a single instruction in one direction.* Machines with
   all moves one way are in C1. In the core (both states reachable from each
   other, two moves in a row possible each way) there are 18,474 machines with
   exactly one instruction in the rarer direction. C3 to C7 cover 16,243 of
   them and 2,231 are in C8. I did not find one argument for the whole family.
   Treating the tape on the far side as a stack needs the stretch between the
   head and the stack to stay uniform, and I could not show that it does. No
   machine of this family with exponential halting times is known to me
   either.
2. *One state cannot reach the other.* C2.
3. *Two instructions one way and three the other.* This is where the residue
   lives (12,184 of its 14,743 machines) and where all seven exponential
   machines are. See above for what does and does not separate them.

## Reproducing the counts

```
cargo run --release -- enum 2 3 --list > all23.txt
cc -O2 -o crossing decidability/structure/crossing.c
python3 decidability/structure/cases.py all23.txt --crossing ./crossing \
    --residue residue.txt --check
```

About two minutes. The script prints the table above and where the seven
exponential machines fall.

The tests of the Lean families, compiled, for comparison with the script
(`leantests/Main.lean` says what each column is):

```
cd decidability/structure/leantests && lake build leantests
.lake/build/bin/leantests < all23.txt             # C4 and C5, both directions
.lake/build/bin/leantests 0,0 1,0 < all23.txt     # one cell and radius 1
./crossing 1 < all23.txt                          # the columns to compare with
```

One cell and radius 1 take about a minute on all representatives, radius 2
about 10 ms a machine, radius 3 up to half a second, radius 4 about 10 s.

Also run while writing this, as checks on the hand arguments and not as part
of them: 4,800 simulated runs for each of C3, C4 and C5 (120 machines, 40
random starts of span up to 10, 1,500 steps), testing the claim each argument
makes about a run: no left-moving instruction twice at a cell; every turn on a
first visit to a non-blank cell; no turn after leaving the hull. No violation.

## Not done

- The counts of C1 and C2 are from `cases.py`, not from Lean. The Lean
  theorems say that a machine passing the test is decided; how many machines
  pass is counted outside the kernel.
- The counts of C3, C4, C5 and C7 are from `cases.py` and `crossing.c` in the
  same way. Each section says on which machines the Lean test was compared
  with the script's.
- For C4 the Lean decider runs for a time exponential in the tape; the
  quadratic bound is by hand. For C3 and C7 the decider's bound is too large
  to run. A window test that the kernel runs faster would need no new proof,
  only another way to compute the labels that `Window.check` checks.
- C6 needs its constants computed.
- C8.
