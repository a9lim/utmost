# `(4, 2)`: the case tree

What general arguments take out of the class, in what order, and what is
left. Companion to [`4x2.md`](4x2.md) (the target) and
[`4x2-open.md`](4x2-open.md) (the 49 machines a span-10 search left open).

Marks, on every claim:

- **[L]** proved in Lean in this repository (`lake build` clean, axioms in
  section 8);
- **[H]** proved by hand in this note;
- **[Lit]** a theorem of the literature, not reproved here and not read in the
  original;
- **[N]** checked numerically, with the range;
- **[C]** conjecture.

Counts are of orbit representatives with a halting transition (state
relabelling and reflection), 55,958,553 in all, as `utmost enum 4 2` gives.
They are exact counts by [`examples/structure.rs`](../../examples/structure.rs),
which puts each machine in the first case it satisfies; the cases are
syntactic properties of the table. A count says how many machines a case
takes, and nothing about whether the case's argument is right.

## 0. The tree

| | Case | Orbits | Share | Mark |
|---|---|---:|---:|---|
| A | **State graph not strongly connected** | 45,967,301 | 82.1% | reduction **[L]** |
| A1 | every component has at most two states, or the only larger one is never left and has no halting transition | 33,503,949 | 59.9% | **[L]**, outright |
| A2 | a three-state component has to be decided | 12,463,352 | 22.3% | **[L]** given the three-state component |
| | … that component is in a family of section 3 | 11,158,522 | 19.9% | family **[L]**; not yet joined to the reduction |
| | … it has a single instruction in one direction | 110,997 | 0.2% | **[Lit]** |
| | … it has bounded margins (section 10) | 922,611 | 1.6% | **[H]** |
| | … its margins are typed (section 11) | 184,464 | 0.3% | **[H]** |
| | … it passes requests down one margin in boundedly many ways (section 16) | 59,133 | 0.1% | **[H]** |
| | … it is in the three-state core | 27,625 | 0.05% | **[Lit]** (`(3, 2)`) |
| B | **Strongly connected** | 9,991,252 | 17.9% | |
| B1 | `OneSided`: no cycle of states moves the head left on balance, or none right | 3,973,972 | 7.1% | **[L]** |
| B2 | `Fenced` (with `BlankKept`): the written part of the tape cannot grow | 1,034,001 | 1.8% | **[L]** |
| B3 | `OneInk`: every instruction writes the same non-blank symbol | 49,728 | 0.1% | **[L]** |
| B4 | `Pushdown`: every instruction moving one way writes a blank | 810,760 | 1.4% | **[L]** |
| B5 | `Sustained`: cells the machine has visited cannot carry the head left for ever, or not right | 1,569,289 | 2.8% | **[L]** |
| B6 | `OneTurn`: a single instruction in one direction | 35,107 | 0.1% | **[L]** for 23,146 (the loop on `1`, and the loop on `0` whose turn writes `1`; section 3.6); **[Lit]** for 11,961 |
| B7 | `Margin`: the cells beyond the input, on either side, only ever hold one of finitely many words (section 10) | 1,999,873 | 3.6% | **[H]** |
| B8 | `Typed`: on each side those cells hold finitely many words, or words of finitely many types that fix how the margin answers the head (section 11) | 282,476 | 0.5% | **[H]** |
| B9 | `Carry`: one side as in B7 or B8; on the other, requests are passed down the margin in a bounded number of ways (section 16) | 121,885 | 0.2% | **[H]** |
| B10 | **Core** | 114,161 | 0.2% | open |

Read downward, each case holds what the cases above it did not take. So:

- settled with nothing taken from the literature: 55,670,663 orbits (99.5%),
  and 23,146 of B6 since section 3.6 was proved for the loop on `1` and for
  the loop on `0` whose turn writes `1`;
- settled if `(3, 2)` and the single-instruction theorem are granted:
  55,844,392 (99.8%);
- open: **114,161 strongly connected four-state machines (0.2%)**.

Until section 10 (2026-12-25) the core was the 2,518,395 machines that B1 to
B6 leave; sections 4 to 8 were written about that core and keep its numbers.
Sections 10 onward are about what `Margin`, `Typed` and `Carry` leave.

None of this moves the cell. A1 is in the kernel, and so are the five
families of section 3 (B1 to B5), each as a `Utmost.Family` for any number of
states and symbols (2026-12-25; section 3 says where each Lean statement
differs from the hand argument). The count of machines a family takes is
still the tool's: the kernel has each theorem, not a table of the class. The
Lean tests accept the same machines as the tool's on every orbit of `(3, 2)`
and on 130,000 random tables of four classes (section 9), and on every
strongly connected orbit of `(4, 2)` (section 22). The families are joined
to the reduction of section 1 in one theorem,
`Decidability.M4N2.decidedBy_of_core`, whose core is counted in section 22
with the Lean tests themselves. The families of sections 10, 11 and 16 (B7,
B8 and B9) are hand proofs. B7 and B8 differ from B1 to B6 in kind: the
property is not read off the table at a glance. The tool builds a finite
table for the machine and checks it, and the hand argument is that a table
which passes the check decides the machine. B9 is again a property read off
the table. The core is open.

A machine of the core can be settled in one of three ways, and this note is
about the first: a structural family theorem (sections 1 and 3); a searched
certificate, a closed set with a rank ([`../certificates.md`](../certificates.md));
or, for a machine with a free loop, a certificate with an exempt set and a
short induction (`lean/Utmost/Exempt.lean`). Section 6 is about which
machines need the third.

## 1. Cutting along a closed set of states **[L]**

A set `S` of states is *closed* if no transition leaves it. Let `T` be the
other states. Then:

- from a state of `S` the run never sees `T`, so it is a run of the machine
  restricted to `S`;
- from a state of `T` the run is a run of the machine restricted to `T`, with
  every transition into `S` turned into a halt, until that machine halts. If it
  halted on a real halting transition the run has halted; if on an exit, the
  run goes on from a known configuration with a state of `S`.

`lean/Utmost/Reduce.lean` proves this for any number of states and symbols.
The restricted machine is `TM.sub M e` for a `StateMap`, which needs one law
only (`back q = some i → emb i = q`), so both sides of an `(m + 1)`-state
machine can be written as `m`-state machines by leaving one state out. Hence
the class `(m, n)` alone is needed to reduce `(m + 1, n)`:

```lean
theorem decidedBy_of_irreducible (d : TM m n → Fin m → Tape n → Bool) (h : DecidedBy d)
    (dCore : TM (m + 1) n → Fin (m + 1) → Tape n → Bool)
    (hCore : ∀ M : TM (m + 1) n, Irreducible M → hasHaltTransB M = true →
      MachineDecidedBy M (dCore M)) :
    DecidedBy (reduceDecide d h dCore)
```

`Irreducible M` says every closed set of states is empty or everything, which
for a machine with at least one state is strong connectivity of the state
graph. The decider runs the `T` side with `Rank.runUntil` up to its halting
configuration and hands the exit to the `S` side (`decideExit_spec`,
`Decider.split`).

**The form asked for.** A `Family` (`Utmost/Family.lean`) is a boolean test
on the table with a decider correct wherever the test passes, so a row of a
class table can pass by it. The reduction is an operation on families
**[L]**:

```lean
def Family.reduce (F : Family m n) : Family (m + 1) n
theorem Family.reduce_complete (F : Family m n) (hF : ∀ N, F.test N = true)
    (M : TM (m + 1) n) (h : F.reduce.test M = false) : Irreducible M
```

`F.reduce` passes the `(m + 1)`-state machines that some closed set cuts into
two machines passing `F`, and decides them. Inside, the work is done on a
`Choice m n := (M : TM m n) → Option (Decider M)`, the same information in
the form in which a decider for a machine can be assembled from deciders for
its parts (`Choice.ofFamily`, `Choice.toFamily`, `Choice.ofPred`,
`Choice.ofClass`, `Choice.noHalt`, `Choice.orElse`, `Choice.reduce`).
`Decidability/NeverLeft.lean` is the two-state instance of the same cut,
proved separately.

**Applied to two symbols** (`lean/Decidability/Reducible.lean`):

- `Reducible.two` is `(2, 2)` as a `Choice`, from `M2N2.decidedBy`. `Reducible.three` and
  `Reducible.four` are two rounds of `reduce`, each with the machines without
  a halting transition added. Their deciders are correct by construction
  **[L]**. That `Reducible.four` takes every machine of A1 is argued by hand
  **[H]**: cut off the last component; the other side, written with three
  states, has a state all of whose transitions halt or at least two
  components, so it is cut again. Four machines are checked by `#guard`,
  against `utmost run`.
- `M4N2.decidedBy_of_cores`: **`(4, 2)` is decided once the irreducible
  machines with a halting transition are, those with three states and those
  with four** **[L]**.
- `Triangular.decider`: the same reduction with only the one-state theorem
  underneath, for any `(m, n)`: machines whose transitions never lead to a
  lower-numbered state **[L]**.

**What the tree uses about three states.** Exactly the hypothesis `h3` of
`M4N2.decidedBy_of_cores`: a computable `c3` with `MachineDecidedBy M (c3 M)`
for every strongly connected `M : TM 3 2` with a halting transition. Nothing
is needed about three-state machines that are not strongly connected. If the
families of section 3 are taken as proved, the statement is needed for 3,958
orbits of `(3, 2)` only (3,625 in its core and 333 with a single instruction
in one direction), which appear as components in 1,304,830 orbits of
`(4, 2)`.

## 2. The same count for the smaller classes

| Class | Orbits | Not strongly connected | Strongly connected | of which core |
|---|---:|---:|---:|---:|
| `(2, 2)` | 625 | 413 | 212 | 0 (3 `OneTurn`) |
| `(3, 2)` | 153,929 | 119,025 | 34,904 | 3,625 (333 `OneTurn`) |
| `(4, 2)` | 55,958,553 | 45,967,301 | 9,991,252 | 2,518,395 (35,107 `OneTurn`) |

`(2, 2)` is in the kernel by another route. For `(3, 2)` the survey found
nothing unresolved at span 10 ([`../survey.md`](../survey.md)) **[N]**, so its
3,625 core machines all look regular; they are the place to test any new
family first.

## 3. Families of strongly connected machines

All are stated for the machine with its exits turned into halts, so they
apply to a component as well as to a whole machine. 3.1 to 3.5 work for any
number of states and symbols. "Beyond the input" means past every cell
that was non-blank or under the head at the start. Each is now a theorem in
Lean (`lean/Utmost/OneSided.lean`, `Fenced.lean`, `OneInk.lean`,
`Pushdown.lean`, `Sustained.lean`), packaged as a `Utmost.Family`; the
paragraph *In Lean* under each says what the kernel has and where the hand
argument had to be repaired. The hand arguments are kept as written.

### 3.1 `OneSided` **[L]**

*Statement.* Give each moving instruction, as an edge of the state graph,
weight `+1` if it moves right and `−1` if left. If no cycle has negative
weight (or none has positive weight), the machine is decided.

*Argument.* Any walk is a simple path with cycles inserted, so its weight is
at least `−(m − 1)`: the head is never more than `m − 1` cells left of the
rightmost cell it has reached. Cells further left are never read again. Once
the rightmost cell reached is beyond the input, each new record finds the
head on a blank with blanks to its right, and what follows depends only on
the state and the `m − 1` cells behind. There are `m · n^(m−1)` such windows,
so either a record repeats one, and the run is periodic and never halts, or
records stop, and the head stays in `m` cells, where it halts or repeats a
configuration. This covers every machine with no instruction in one
direction, and every machine with one such instruction that is not a
self-loop. The case where the head stays within one cell of the furthest cell
reached (never two left moves in a row) is case C1 of
[`2x3-structure.md`](2x3-structure.md) and is in the kernel
(`Utmost/Frontier.lean`).

*In Lean.* `OneSided.machineDecidedBy`, test `noLeftB M || noLeftB M.reflect`.
The hypothesis is a potential on the states (`Drift M h`: `h` rises by at
most one along a right move and falls by at least one along a left move),
which exists exactly when no cycle moves left on balance. The proof does not
go by records and windows: with a potential bounded by `B` the head is never
more than `B` cells left of a cell it was on, so between the first and the
last crossing of a boundary to the left it stays on `2B + 1` cells, a halting
run repeats no configuration, and the crossing lemma
(`Crossing.machineDecidedBy`) does the rest. No gap in the hand argument. The
decider runs the machine for a number of steps computed from the crossing
bound, which is far too large to run.

### 3.2 `Fenced`, with `BlankKept` **[L]**

*Statement.* Say the machine is *fenced on the right* if, for every state `q`
that some right-moving instruction leads to, the following walk never leaves
a non-blank symbol behind and comes back: start in `q` on a blank with blanks
to the right, and follow the instructions for a blank. While the walk has
only moved right it may write anything; once it turns it must have written
only blanks, and must write only blanks after. A machine fenced on both sides
is decided. `BlankKept` (every instruction that reads a blank writes one) is
the special case counted separately in the tool.

*Argument.* When the head steps past the last cell of the input it is in such
a state `q` on blanks. While it only moves right it reads fresh blanks, so its
states follow the blank instructions; if they repeat it runs away and never
halts, whatever it writes. If it turns having written only blanks, it is
still on blanks, and stays so; its states are again a function of `q`, and
within `m(m + 3)` steps it has halted, returned, or shown every state it will
ever be in. So a visit beyond the input halts, never returns, or returns in a
state `ret(q)` with the tape unchanged, and which of these is read off the
table. With both sides fenced, the tape outside the input stays blank and the
run is a walk on finitely many configurations (state, position, contents of
the input's cells). Case C5 of `2x3-structure.md` is the case where no visit
returns.

*In Lean.* `Fenced.machineDecidedBy`, test `fenceB M && fenceB M.reflect`;
one family for both rows of the tool, since `BlankKept` always passes the
fence test. No error in the hand argument. Two steps are made explicit. That
a visit which has not ended in `m(m + 3)` steps never comes back is not
proved; the test asks for a certificate instead (two of the walk's first
`m + 1` configurations in the same state, the later one no nearer), and that
this certificate is always there is argued in the module and checked against
the tool, not proved. And "a walk on finitely many configurations" needs the
tape outside the input to be blank at every time the head is inside it, which
holds because a visit that wrote a non-blank never returns (`Good`,
`progress`). The decider runs the machine for
`(m(m + 3) + 2) · m · h · n^h + m(m + 3) + 1 + m` steps on a tape given on
`h` cells.

### 3.3 `OneInk` **[L]**

*Statement.* If every instruction writes the same non-blank symbol `a`, the
machine is decided.

*Argument.* Every visited cell holds `a`, so the visited cells are one solid
block. Inside the block the head reads only `a` and its motion is the
eventually periodic walk of the `a`-instructions: it stays near where it
entered, or crosses the block in a state that depends on the block's length
modulo the period. Each time it leaves the block beyond the input it reads a
blank, and the block grows by one cell. So the pair (state and side on
leaving, length modulo `K`) for a suitable `K` determines the next pair, and
the sequence of pairs is eventually periodic.

*In Lean.* `OneInk.machineDecidedBy`, with the tool's test. **The hand
statement is false as written and true with two additions.** The pair (state
and side on leaving, length modulo `K`) determines the next pair only once
the block is at least `m` cells long: a walk can cross a short block and yet
halt or turn back inside a longer one of the same length modulo `K`. And
until the input is used up, the symbol under the head and what is left of the
input on each side are part of the state. With both, and `K = m!`, exits that
agree in this sense have successors that agree (`hop_sim`), and a halting run
steps off the block fewer than `m + 2mn(|L| + 1)(|R| + 1) · m!` times
(`go_bound`). The traversal lemma is `res_add`. The decider follows the
exits. The theorem does not need the symbol to be non-blank.

### 3.4 `Pushdown` **[L]**

*Statement.* If every left-moving instruction writes a blank (or every
right-moving one), the machine is decided.

*Argument.* A visited cell to the right of the head was last left by a
left-moving instruction, so it is blank. Beyond the input the head therefore
always finds a blank when it moves right, and the machine is a deterministic
pushdown system: control is the state and the symbol under the head, the
stack is the tape to the left, a right move pushes, a left move pops. Halting
of such a system is decidable by the standard summaries (for each control,
whether the run from there halts, goes on for ever, or pops, and in which
control); the bottom of the stack is the input followed by blanks, on which
popping is a function on finitely many controls. The cells of the input to
the right are read once each and split the run into finitely many such
phases.

*In Lean.* `Pushdown.machineDecidedBy`, test `popsB M || popsB M.reflect`.
**A gap in the hand argument, closed.** With cells of the input still to the
right, "halts, goes on for ever, or pops" does not say whether the run on
blanks ever climbs as far as the next input cell, where it stops being a run
on blanks. The summary in Lean (`ex`) carries the headroom: the number `a` of
blank cells right of the head and the number `j` of input cells beyond them.
Fuel `m · n · (a + j + 1)²` is enough for it (`ex_fuel`). Two consequences:
below the input the run can pop `m · (|S0| + 1)` blank cells before it must
repeat, not `m`; and the repeat argument needs that a pop which returns all
its input never read any (`ex_shift`). The family is not narrowed. The
decider follows the stack and does not run the machine for a number of
steps.

### 3.5 `Sustained` **[L]**

*Statement.* Fix a depth `d` (3 in the counts). A *window* is a sequence of
`d` instructions that could be consecutive in a run whose left moves all land
on visited cells: each starts in the state the last one ends in, and reads a
symbol that is possible, in this sense. If the cell under the head was
written inside the window, it holds what was written. If not, and the head
has just moved left, the cell holds a symbol that some right-moving
instruction writes. Otherwise anything. Windows form a graph (drop the first
instruction, append a possible next one), with gain `+1` on a left move and
`−1` on a right move. If no cycle of this graph has positive gain (or none
for the mirror image), the machine is decided.

*Argument.* The second rule is sound because a visited cell that the head
enters from the right was last left to the right. So every stretch of a run
in which all left moves land on visited cells is a walk in the graph, and
with no positive cycle its net leftward travel is at most some `C` (the
number of windows plus `d`). Let `a` be the leftmost visited cell.

- If the head is ever more than `C` cells right of `a`, it can never reach
  `a − 1`: the stretch up to its arrival at `a` would travel too far. So no
  left move lands on an unvisited cell again, the bound holds from then on
  between any two moments, and the head stays within `C` cells of its
  rightmost position. This is the situation of 3.1.
- Otherwise the head stays within `C` cells of `a` for ever, and the mirror
  image of 3.1 applies, with the leftmost visited cell as the record.

Either way a bounded simulation decides. Depth 1 already uses which symbols
each direction writes; `OneSided` is the same statement without the
restriction to visited cells. At depth 5 the case takes about 61,000 more
four-state machines (measured before `Fenced` was added to the tool).

*In Lean.* `Sustained.machineDecidedBy d`, for every depth `d`, test
`sustainB M d || sustainB M.reflect d`; depth 3 is the row of the tree. The
hypothesis is a potential on the windows (`Pot`), which exists exactly when
the graph has no cycle moving left on balance. No error in the hand
argument; three points are made explicit. The "plus `d`": a stretch is a
walk in the graph only from `d` steps in, since before that the history
reaches back to moves that may have landed on new cells. The two cases of the
argument are two phases of one run, so the crossings of each are bounded and
added. And the second rule rests on the invariant that every cell from the
leftmost visited one up to the head holds a symbol some right move writes
(`written`). The proof ends in the crossing lemma, as 3.1 does, and the
decider's number of steps is as large. At depth 0 the Lean test is not off:
it passes when no instruction moves left, or none right.

### 3.6 `OneTurn` **[Lean, but for the loop on `0` whose turn writes `0`: by hand in outline, else Lit]**

Two symbols and a single left-moving instruction. The tool's test is that and
nothing more (`lefts == 1`, or one right-moving instruction), tried after the
cases above. After them it is needed for 35,107 four-state and 333
three-state orbits. The literature gives the whole case to Pavlotskaya (a
two-symbol machine with one left instruction has a decidable halting
problem). I have not read that proof. What follows was worked out here.

**The shapes.** Say the instruction is `δ(q, a) = (b, L, q')`. If `q' ≠ q`
the machine never moves left twice in a row, so the head is never more than
one cell left of the rightmost cell visited; that is 3.1 at its simplest. If
`q' = q` and `b = 0` every left move writes a blank and 3.4 applies. So what
reaches this case is a loop that writes `1`, and all 35,107 are that (checked
on the list). Two shapes are left, by the symbol the loop reads.

| shape | four-state orbits | of them in the Lean core | three-state |
|---|---:|---:|---:|
| (B) `δ(q, 1) = (1, L, q)` | 11,185 | 4,230 | 103 |
| (A) `δ(q, 0) = (1, L, q)`, turn writes `1` | 11,961 | 401 | 115 |
| (A) `δ(q, 0) = (1, L, q)`, turn writes `0` | 11,961 | 955 | 115 |
| | 35,107 | 5,586 | 333 |

"In the Lean core" is what the first eleven routes of the class theorem
leave (`margin` and `typed` take the rest of the 35,107; section 22). Since
then `sweep` has taken 986 of the 1,356 of shape (A) there, and 370 were
left: 264 with the turn writing `1`, which the argument below now takes, and
106 with the turn writing `0`.

Two facts hold in both shapes, with `hi` the rightmost cell visited. Every
cell right of the head up to `hi` holds `1`: it was last left by the loop.
And every instruction but the loop moves right or halts.

**Shape (B): proved, and in Lean** (`lean/Utmost/OneTurn.lean`, any number
of states). The loop runs left over ones without changing them and stops at
the first `0`, where `δ(q, 0)` halts or is `(c, R, p)`.

1. *Past the tape.* Once `hi` is beyond the stored tape the head is on `hi`,
   on a blank, and a `0` never sends this machine left. So all moves left
   happen while `hi` is within the tape.
2. *The turn keeps the `0`, or halts.* Then that `0` is a wall: the machine
   comes down to it only in `q`, and leaves it as it was.
3. *The turn writes `1`.* Then the machine walks right from `p` over the
   ones it came down. Follow the walk while its instructions read `1`, write
   `1` and move right.
   - *The walk reaches `q`*, after `i₀ < m` steps. If the head is ever more
     than `i₀ + 1` cells left of `hi`, then after the turn the walk is back
     in `q` on a `1` with ones all the way down to the turn: it runs left
     again and stops further left, round after round. The machine never
     halts. So in a halting run the head stays within `i₀ + 1` cells of `hi`.
   - *The walk does not reach `q`.* Then it ends by writing a `0` (a wall
     above the turn), by halting, or by stepping onto a new cell. So a run
     left that starts on a cell already visited ends above the last turn,
     and only a run left that starts on a new cell, which then held a `1` of
     the starting tape, can pass the lowest cell reached so far, by one cell
     at most past the tape's left end. The head never goes more than one cell
     per `1` on the starting tape left of the tape.

   Either way the head of a halting run is never more than
   `2·right + left + m + 2` cells left of `hi`, so between two crossings of a
   boundary to the left it stays on a window of that width, and the crossing
   lemma with a bound for each tape gives the decider.

The three claims were first checked by simulation: 3,000 of the 11,185, a
dozen random tapes each from every state, no exception.

*In Lean.* The depth bound above, for any number of states
(`OneTurn.boundedOn`, and `boundedOn_hop` for depth one when `q' ≠ q`), with
the crossing lemma for a bound that depends on the tape. Of the 35,107,
11,185 have shape (B), 4,230 of them in the Lean core, and of the 333, 103.
All 11,185 have the loop moving right, so they pass by the mirror image; in
876 of them the walk reaches `q`, and none of those is in the Lean core. The
theorem and the test are below, after shape (A).

**Shape (A).** The loop runs left turning zeros into ones and stops at the
first `1`, where `δ(q, 1)` halts or is `(c, R, p)`. Since cells between the
head and `hi` hold `1`, the loop can start only on a cell the head is on for
the first time. So a run is a sequence of *rounds*: from a new cell `y`
holding `0`, left to the nearest `1`, at `x = y - d`; then right again over
the `d + 1` ones, in the states `u_0 = q, u_1, …, u_d`, where `u_{i+1}` is
the state `δ(u_i, 1)` leads to, writing `ω_0 = c, ω_1, …, ω_d`, and onto the
next new cell in `u_{d+1}`; then right over new cells until `q` meets a `0`
again. The walk's instructions all read `1`, so `u` and `ω` are one fixed
sequence each, periodic after at most `m` terms.

*The crossings are bounded by how far right the head gets* (every `c`). Let
`γ` be `1` when the head is right of a boundary `β`, in `q`, on a `0`, and
`0` otherwise. At every moment

    (crossings of β from right to left) + γ  ≤  hi − start + 1.

A step of the loop has `γ = 1` before it, and it is a crossing only if it
lands left of `β`, where `γ = 0`. A step right onto a cell already visited
lands on a `1`, so `γ = 0` after it. A step right onto a new cell raises
`hi`. So a bound on `hi` in halting runs gives the decider, and the rest is
about `hi`.

**Shape (A) with `c = 1`, or with `δ(q, 1)` halting: the bound, by hand.**

1. *A run left over nothing but zeros never ends*: the machine is in `q` on
   a `0` with zeros all the way left, and that stays so. Hence a halting run
   stays right of the tape's left end and writes nothing left of it.
2. *The frontier system.* Take the head on a new cell `y` beyond the stored
   tape, in state `s`, and let `d` be the distance to the nearest `1` below.
   What happens until the next new cell depends on `(s, d)` only:
   - `s ≠ q`: `δ(s, 0)` halts; or writes `0`, giving `(s', d + 1)`; or
     writes `1`, giving `(s', 1)`.
   - `s = q`: a round. It halts if one of `u_0, …, u_d` halts on `1`. If not
     it arrives on `y + 1` in `u_{d+1}`, and the nearest `1` is now at
     distance `1 + tz(d + 1)`, where `tz(i)` counts the zeros at the end of
     `ω_0 … ω_{i-1}`. Since `ω_0 = 1` that is at most `d + 1`: the `1` the
     round stopped at is still there, and nothing below it is read again.

   So `hi` is where the system started plus the number of steps it has made.
   (With no `1` at all on the tape, `q` on a new cell is case 1 and the other
   states do as above.)
3. *It is a counter with resets.* Carry `a = u_d` along with `s`, so that the
   control is `(s, a)`, `m²` values, and the counter is `d`. Let `u` have
   period `λ` after at most `m` terms. If the periodic part of `ω` holds a
   `1` then `tz ≤ m` always, and every round lands at `d ≤ m + 1`. If it
   holds none, let `k < m` be the place of the last `1` of `ω`: for `d ≥ k`,
   `tz(d + 1) = d − k`, so the round lands at `d + 1 − k`, and for `d ≥ 2m`
   the state to carry there, `u_{d+1−k}`, is `u_{d + k(λ−1) + 1}`: what
   `k(λ − 1) + 1` more steps of the walk make of `a`. So from `d = 2m` up a
   step either halts, or adds a fixed number, at most `1`, to `d` without
   reading it, or lands at `d ≤ 2m + 1` (a *reset*: a `1` written on a new
   cell, or a round in the first case).
4. *The bound.* `lean/Utmost/Threshold.lean` proves that a system whose steps
   from `H` up do not read the counter and raise it by at most `D`, and from
   below `H` land at `J` at most, keeps its counter at or under
   `L₀ + J + H + N·D` in a run that halts, `N` the number of controls. The
   stretch after the last reset is such a run, of the system with the resets
   made halts; it halts, since if not the real run would follow it for ever;
   and it starts at `L₀ ≤ J`, or at `d₀` if there was no reset. With
   `N = m²`, `H = 2m`, `D = 1`, `J = 2m + 1` and
   `d₀ ≤ left + right + 1` (by 1):

       d  ≤  K = d₀ + 6m + 2 + m²,

   and a run that halts repeats no configuration, so the system makes fewer
   than `m²·(K + 1)` steps and `hi < right + 1 + m²·(K + 1)`.

Probed (`probe1.py`, not kept) before formalising, on the 264 machines of
this shape that the Lean core then held and on 250 three-state ones, eight
random tapes each from every state: the system gives the state and the
distance at every new cell beyond the tape, the crossings never exceed
`hi − start + 1`, `tz ≤ m` in the first case and `tz(d + 1) = d − k`,
`u_{d+1−k} = σ^{k(λ−1)+1}(u_d)` in the second. No exception.

*In Lean* (`lean/Utmost/TurnLoop.lean`, any number of states).
`TurnLoop.boundedOn`: a machine whose one instruction moving left is
`δ(q, 0) = (1, L, q)`, with `δ(q, 1)` halting or writing `1`, crosses every
boundary at most `2·(right + m²·(K + 1) + 2) + 1` times before it halts,
`K = left + right + 6m + 3 + m²`. The proof is the one above, with these
differences.

- One threshold, `2m`, serves both cases of step 3, and the first case is
  proved as `tz ≤ 2m`; the hand version has `m` there.
- A state that halts on `1` counts as a state the walk stays in, writing
  `1`. A walk that halts is then an instance of the first case, and "the
  turn halts or writes `1`" is the one condition `wr M q = 1`.
- The system is defined on every `(s, a, d)`, and it agrees with the system
  that has no resets only where `a = u_d`, which holds along a run
  (`cons_run`). `Threshold` wants its hypothesis for every counter, so the
  system without resets reads the state to carry from `a`, not from `d`.
- With no `1` on the tape the system runs with a counter that means nothing
  (`Mode.blank`). Its rounds are then wrong, and never taken: `q` on a new
  cell with a blank tape is case 1.
- The lemma for resets (`Resets.halts_within`) is stated for any two systems
  that differ only where one halts and the other lands at `J` at most.

**The theorem.** `OneTurn.machineDecidedBy`, for any number of states: a
two-symbol machine with exactly one instruction moving left is decided from
every state and tape unless that instruction is the loop
`δ(q, 0) = (1, L, q)` and `δ(q, 1)` writes `0`; the same for one moving
right. The test is `oneB M || oneB M.reflect`, the family `OneTurn.family`.
The decider is `Pushdown`'s when every left move writes a blank and a
bounded simulation otherwise, the crossing lemma with the sum of the two
bounds. The same test written again in Rust (`examples/oneturn_flags.rs`)
agrees with the Lean one (`decidability/open4x2/OneTurnFlags.lean`), as do
the tests of the two shapes, on all 403,361 orbits of `(3, 2)`, on 200,000
random `(4, 2)` tables, on the 35,107 and on the 370. Of the 35,107 the test
passes on 23,146, the 11,185 of shape (B) and the 11,961 of shape (A) whose
turn writes `1`; of the 370 on 264.

**Shape (A) with `c = 0`: by hand in outline, not in Lean.** This is what the
theorem leaves: 11,961 of the 35,107, and 106 of the 370. The turn erases
the `1` it stopped at, so `1 + tz(d + 1)` can be `d + 2` and the next round
reaches below: the tape left of `hi` is a stack of blocks `1 0^{d-1}`, a
round replaces the top one by `ω_0 … ω_d`, and the block lengths are counters
read through `u`, that is, exactly below `m` and modulo the period above.
The machine is a deterministic pushdown system on them. That is decidable,
with a bound on the returns past a boundary that does not depend on the tape
beyond it; I have not written the bound out.

### 3.7 Counts by case and by size of the hardest component

| Case | on 2 states | on 3 states | on 4 states |
|---|---:|---:|---:|
| `OneSided` | 12,449,438 | 6,903,096 | 3,973,972 |
| `BlankKept` | 712,728 | 1,091,922 | 584,820 |
| `Fenced` | 119,264 | 544,470 | 449,181 |
| `OneInk` | 238,936 | 181,851 | 49,728 |
| `Pushdown` | 479,504 | 1,052,778 | 810,760 |
| `Sustained` | 180,375 | 1,384,405 | 1,569,289 |
| `OneTurn` | 180,681 | 110,997 | 35,107 |
| Core | | 1,193,833 | 2,518,395 |

and 19,143,023 machines whose hardest component is a single state. The
two-state column is in the kernel whatever its case (A1).

## 4. Direction counts

A machine with one halting transition has seven moving instructions, so one
direction has at most three. For the strongly connected four-state machines,
by the number of instructions in the scarcer direction:

| Scarcer direction | Machines | Taken by 3.1–3.5 | `OneTurn` | Core |
|---:|---:|---:|---:|---:|
| 0 | 173,326 | 173,326 | | |
| 1 | 1,177,088 | 1,141,981 | 35,107 | |
| 2 | 3,427,110 | 2,856,619 | | 570,491 |
| 3 | 5,213,728 | 3,265,824 | | 1,947,904 |

With no instruction in a direction the machine is one-way (3.1). With one, it
falls by hand unless that instruction is a self-loop. With two or three there
is no general theorem here: the core begins at two. In `(3, 2)` the core
machines all have two instructions one way and three the other; the split
three and four is new at four states and holds 77% of the core, and 37 of the
49 machines of `4x2-open.md`.

On how `(3, 2)` was done: I did not read Pavlotskaya's 1978 proof, so I cannot
say which of its steps fails at four states. What this tree shows is narrower.
A free exchange loop (section 6) uses six or seven moving instructions in the
four machines known to have one, and a three-state machine with a halting
transition has five.

## 5. The core

2,518,395 strongly connected four-state machines, each of which

- can be carried arbitrarily far both ways by cycles of the window graph of
  3.5, so it can sweep in both directions over what it has written;
- can grow its written tape on at least one side;
- writes both symbols in at least one direction, and is not confined by any
  of 3.1–3.4.

By halting transitions: 2,414,709 with one, 103,033 with two, 653 with three.
In 371,943 of them every instruction moving one way writes `1`, so the
visited cells on one side of the head are always a solid block of ones: these
are unary counters by construction, and hold 18 of the 49 (among them the
`5/3` machine `---1LB_0RC0RB_1LD1RC_1LD1LA`). 1,310,036 are fenced on one
side (3.2), 1,208,359 on neither.

**What the surveys say about it [N].** They were not rerun. At span 10, 153
machines of the class had a run unresolved at 4,000 steps
([`../data/4x2_open_span10.tsv`](../data/4x2_open_span10.tsv)). All 153 are in
this core: the families take none of them, at depth 3 or 5. So the families
remove only machines the survey already found easy, and the core is where
everything hard is; but the survey does not say the other 2.5 million core
machines are regular, only that their runs from spans up to 10 were resolved.
A general argument for them is missing, and one certificate each is not a
route.

**The 153.** A search certified 101. The 49 it left are worked out in
`4x2-open.md`. The other three it did not reach; single traces here:

- `---0LB_1LC0LA_0LD0LC_1RD1RB`: the nine-fold halter of `../survey.md`.
- `---0LB_1RB0RC_1LD1RC_1RC0LA`: **a fourth free loop.** From `C` on the
  blank just right of a block `1^n`, blank elsewhere: for `n` even it comes
  back to the same shape with `1^(3n/2 + 2)`, for `n` odd it halts. With
  `y = n + 4`, `y ↦ 3y/2` while `y` is even, so every such start halts, after
  `v_2(n + 4)` rounds. Derived in section 6 **[H]**; checked for `n ≤ 64` with
  no mismatch, and from `n = 28` (`y = 32`): five rounds, halt at step 200,185
  **[N]**.
- `0LB---_0RC0LC_1LA0RD_0RB1RD` from `C:1011111[1]`: no halt in 2·10⁶ steps,
  span 2,684; the tape is `101 0^(4k) …(1000)^j [·](0011)^i`, with `k` growing
  by one a cycle. It looks like a bouncer with a quadratic clock **[N]**, one
  trace.

**Which machines need a valuation argument.** Four are known; section 6 is
about whether there are more.

## 6. Free loops: the list the third route has to cover

A *free loop* here is a round trip that restarts from the tape alone: a family
of configurations `C(n)`, blank beyond the block on the side it grows into,
with `C(n)` leading to `C(n')`, `n' > n`, for every `n` of some residue
class, and no cell of the input used up. Its runs can go round any number of
times and still halt, which no closed set with a rank follows
(`4x2-open.md`, section 6); it needs an exempt set (`Utmost/Exempt.lean`).

**The known list.** The kernel theorems are in
`lean/Decidability/M4N2Free.lean`.

| Machine | Loop | Rounds | In the kernel |
|---|---|---|---|
| `---0LB_1RB1RC_1LA0RD_1LA1RD` (#2) | `y ↦ 3y/2`, `y = n + 3` even | `v_2(n + 3)` | `m2_decided` |
| `---0LB_1RB1RC_0LD0RD_1LA1RD` (#4) | the same | the same | `m4_decided` |
| `---1LB_0RC0RB_1LD1RC_1LD1LA` (#27) | `u ↦ 5u/3`, `3 ∣ u`, `u = 2m + 5` | `v_3(u)`, then a paid step or a halt | `m27_decided` |
| `---0LB_1RB0RC_1LD1RC_1RC0LA` | `y ↦ 3y/2`, `y = n + 4` even | `v_2(n + 4)` | `free4_decided` (since 2026-12-25) |

**The fourth machine.** It is new here, and the third route covers it up to
one induction. Its table: `A0` halts, `A1→0LB`, `B0→1RB`, `B1→0RC`,
`C0→1LD`, `C1→1RC`, `D0→1RC`, `D1→0LA`. Take `C` on the blank just right of
a block of `b` ones with a blank before it, and any word `L` before that
**[H]**:

- *Round*, `b ≥ 2`: `C:L 0 1^b[0] → C:L 111 0 1^(b−2)[0]`. `C` adds a 1. Then
  `D`, `A`, `B` erase three ones going left and `C`, `D`, `C` put them back,
  which leaves `D` one cell further left, seven steps a cell, as long as it
  has two ones to its left. With one left, `D` and `A` erase two ones, `B`
  reads the blank before the block and writes three ones, erases the next,
  and `C` runs to the end. Two ones are traded for three.
- *Halt*, `b = 1`: `D` erases the one and `A` reads the blank before it.
- *Reset*, `b = 0`: `C:L 0[0] → C:L 11[0]`: `C` adds a 1, `D` fills the blank
  and `C` steps past.

On a blank tape `C:1^n[0]` is the case `b = n`, `L` empty: `n` even gives
`C:1^(3n/2)0[0]` and then `C:1^(3n/2 + 2)[0]`; `n` odd halts. With a word to
the left, each reset uses up one blank of it, which a rank can count.

`utmost rank '---0LB_1RB0RC_1LD1RC_1RC0LA' --exempt 'B:[0]001*' --splits 1`
finds the rest in 3 s: a closed set (2 × 5 side states, 80 classes), and a
rank of 24 levels outside it and the exempt set `B:[0]00 1^k`, which the
round from `C:1^n[0]` passes through. Both are checked by the kernel in
`lean/Decidability/M4N2FreeMore.lean`, and

```lean
theorem free4_decided_of_exempt
    (hE : ∀ q t, (free4Closed.mark free4Exempt).inN q t = true →
      Utmost.Rank.Reaches free4 (Utmost.Rank.settled free4Closed) (.running q t)) :
    Utmost.MachineDecidedBy free4 …
```

decides the machine given `hE`: every `B:[0]00 1^k` on a blank tape halts or
enters the closed set. By the rules it halts for `k ≥ 1` (`k = 0` runs right
for ever, inside the closed set) **[H]**; by simulation for `1 ≤ k ≤ 40`
**[N]**. *Update, 2026-12-25:* `hE` is now proved in the same file
(`free4_exempt_settles`, by the induction of `Loop.exempt_halts` in
`M4N2Free.lean` with these three rules), so `free4_decided` holds outright;
`lake build` is clean and both theorems use `propext` and `Quot.sound` only. Without the
exempt set the search finds no rank, and with `C:1*[0]` or `C:1*01*[0]` as
the exempt set it finds none either.

**What the structure says [H].** A free loop is in the core, because each
family of section 3 rules one out:

- in `OneSided` and `Sustained` machines the head cannot make round trips of
  unbounded length over its own writing (3.1, 3.5);
- in `Fenced` machines the written part of the tape cannot grow (3.2);
- in `OneInk` machines the sequence of exits from the block is eventually
  periodic with a lead-in bounded by the table (3.3), and in `Pushdown`
  machines each cell of the input is popped once, in a bounded number of
  steps, and what follows on blank tape is periodic (3.4). Either way a run
  ends within a bounded number of round trips, or never.

Inside the core the static analysis of this note does not narrow the list. It
gives one handle: in a core machine fenced on a side, a loop that restarts at
the fence needs an arriving state that comes back (539,362 of the 1,310,036
fenced core machines have one; #27 is among them). It does not produce the
list.

**What a probe says [N].** `open4x2/unary.py` runs every state and head
symbol on eight unary and period-2 shapes on a blank tape, `n ≤ 64`, and
reports halting runs that touch many times the cells they started with. It
had been run on the 49. Run here on the other 104 machines of the 153
(142 s):

- 101 show nothing;
- `---0LB_1RB0RC_1LD1RC_1RC0LA` shows the free loop above (360 cells touched
  from 28);
- two certified machines, `0LB0LA_1RB1RC_1LA0RD_1RA---` and
  `---0LB_1RC1LD_1LA0RB_1RC0LC`, show a fixed multiple on the shapes
  `(10)^n`: about `6n` and `10n − 4` cells, linear in `n`. That is one
  multiplication that spends the pattern, not a loop.

So **among the 153 the free loops are these four** as far as this probe
sees, three of them already decided.

**Outside the 153: not known.** The span-10 list does not have to contain
every free loop. Three rounds from a block of five cells cost a few hundred
to a few thousand steps, which is under the survey's cap of 4,000, and then
the run halts and counts as resolved. The four above were listed because some
small start reaches a block of high valuation (`B:1010[1]` reaches `1^12`,
`y = 16`, in the fourth). The direct answer would be the same probe over the
2.5 million core machines on blank-tape starts. That is a survey over the
class; I did not run it, and the list is not complete without it or an
argument in its place.

## 7. A second free class

With one free residue class a loop ends by a valuation, and the third route
covers it. The question, from section 7 of `4x2-open.md`: every multiplier
trades `p` cells for `q` per round trip and the leftover selects what happens
next; a Collatz-type problem needs two leftovers that both restart the
exchange from the tape alone. Is there room for that in four states?

**I did not settle it.** What follows is what the structure gives.

1. **Both-way sweeps are necessary [H].** A machine with an exchange travels
   arbitrarily far both ways over its own writing, so by 3.5 it is in the
   core, and so are all four free loops and all 153 **[count]**.

2. **At a fence the leftover is a state [H].** For a core machine fenced on a
   side (1,310,036 of them), the written tape never grows on that side, and
   by 3.2 a visit past its end is a function of the arriving state alone:
   halt, never return, or return in `ret(q)` with the tape as it was. So at a
   fence the classes of a leftover are the arriving states, and the tool
   counts them. In #27 the fence is on the left and the arrivals are `B`
   (returns: the free class), `A` (halts) and `D` (never returns), which is
   the three-way split of `4x2-open.md`.

   | Arrivals at the fence | Core machines |
   |---|---:|
   | none comes back (the fence ends the run) | 770,674 |
   | one comes back | 446,054 |
   | two come back, none halts | 66,391 |
   | two come back, one or two halt | 16,638 |
   | three come back (none halts) | 10,279 |

   Two free classes and a halting class that are told apart at a fence need
   the fourth row. Those 16,638 machines are where a fenced counterexample of
   this kind has to be. In them the blank instructions of the two returning
   states write blanks, so at most two instructions can turn a blank into a
   one, and only one if the halting state's blank instruction is the halt.
   None of the 93,308 machines with two or more returning arrivals is among
   the 153 **[N]**. In `(3, 2)` the fourth row is empty **[count]**.

   This does not prove that the 16,638 cannot multiply, and it says nothing
   of leftovers told apart elsewhere.

3. **Without a fence the leftover need not be at an end.** #2, #4 and the
   fourth free loop are not fenced; they grow at both ends. In #2 the halting
   leftover is `A` reading a cell the machine itself erased, in the middle of
   the tape. For the 1,208,359 machines of this kind I have no statement like
   2.

4. **What the four free loops have in common [H, from the tables].** The
   exchange itself uses six of the seven moving instructions in #27 and all
   seven in #2, so the leftovers are served by instructions that also run the
   loop. In #27, `D` reading a blank is the sweep that refills the right
   block; at the left end the same instruction runs away, which is why the
   class `m ≡ 0` cannot restart. One leftover finds a restart (`B` reading a
   blank is also the turn at the far end), one is the halt, and nothing is
   left for a third. This is a description of four tables. It is not a proof
   that no table does better, and I could not turn it into one: a leftover
   can be recorded in the tape near the end, not in the state, as in #2.

5. **Where a counterexample would be [N].** If it shows itself on some start
   of span at most 10 by a run longer than 4,000 steps that no closed set
   explains, it is among the 153, and there none has been seen: the probe
   of section 6 finds four free loops among them, each with one free class. With rounds of about `n²` steps
   and a third of the orbits ending each round, a two-class machine would
   probably show at that size, but not certainly.

So: **not proved, not refuted.** The sharpest finite question I can state is
whether any of the 16,638 machines of row four has an exchange at all.

## 8. The route, with what remains

1. **Kernel today:** A1, 59.9% of the class; the conditional theorem
   `M4N2.decidedBy_of_cores`; and, of the core, the three free loops decided
   on `main`.
2. **The five families in Lean: done** (2026-12-25), each a `Utmost.Family`
   for any `m` and `n`, and joined to the reduction (section 22): the
   kernel's theorem reads "`(4, 2)` is decided once `(3, 2)` and the
   four-state core are". Each soundness proof uses `Classical.choice`; the
   tests and deciders do not, so a class decider is better built from
   `OneSided.decide`, `Fenced.decide` and the like and not from the `decide`
   field of a `Family` value, which carries the proof. Counted after the
   other four, `OneInk` takes 5,328 strongly connected four-state orbits (of
   its 49,728) and 12,333 with a three-state component; `Sustained` takes
   the rest.
3. **`(3, 2)`:** 3,958 orbits beyond the families, all regular at span 10
   **[N]**. Either Pavlotskaya's proof is formalised, or new families are
   found there first, where the core is 700 times smaller.
4. **The four-state core, 2,518,395 orbits.** A table of certificates in the
   style of `Cell.lean` is not a route at this size (the class has `17^8`
   codes before symmetry), so further families are needed. Half the core is
   fenced on one side, which makes those machines run on a half-line with a
   wall whose effect is a finite function; that is the next structure I would
   try to use.
5. **Free loops:** four known, all with one free class; three are in the
   kernel on `main`, and `---0LB_1RB0RC_1LD1RC_1RC0LA` has its certificate
   there but not its induction. The list is complete only as far as a probe
   of the 153 goes (section 6).
6. **The second free class:** open (section 7).

## 9. What was run, and where

Run in this session:

- `cargo run --release --example structure -- 4 2 [--core FILE]`: every count
  above (25 s; 2.5 min with `--depth 5`). The same for `2 2` and `3 2`.
  `--list FILE` names the case of each machine in a file; it gave "Core" for
  all 153.
- `cd lean && lake build`, after merging `main`: 52 jobs, no warning, no
  `sorry`. `#print axioms`: `decideExit_spec` and `Decider.split` use
  `propext`; `Choice.reduce`, `Choice.reduce_complete`, `Family.reduce`,
  `Family.reduce_complete`, `decidedBy_of_irreducible`, `Reducible.three`,
  `Reducible.four`, `M3N2.decidedBy_of_core`, `M4N2.decidedBy_of_cores` and
  the decider `M4N2.decide` use `propext` and `Quot.sound`.
  `Triangular.decider` also lists `Classical.choice`, which enters through
  the proof `OneState.decidedBy` that it carries, not through the function it
  runs.
- `python3 ../open4x2/spans.py`: the traces of section 5, and
  `spans.py --block '---0LB_1RB0RC_1LD1RC_1RC0LA' C 64` for the rule of the
  fourth free loop.
- `python3 ../open4x2/unary.py SPEC` on the 104 machines of the 153 that are
  not among the 49 (142 s): section 6.
- `utmost rank '---0LB_1RB0RC_1LD1RC_1RC0LA' --exempt PATTERN --splits 1` for
  three patterns (3 to 6 s each), and with `--lean free4` for the module.
  `free4_decided_of_exempt` uses `propext` and `Quot.sound`.

- `cargo test --release` on the merged tree: passes (19 s). Nothing under
  `src/` was changed on this branch.

Run on 2026-12-25, for the Lean families:

- `cargo run --release --example family_flags -- FILE`: the five tests of
  `structure.rs`, each on its own, for every machine of a file
  (`examples/family_flags.rs`; the test functions are copies).
- The five Lean tests (`OneSided.family`, `Fenced.family`, `OneInk.family`,
  `Pushdown.family`, `Sustained.family 3`), run by the Lean interpreter on
  the same files (`decidability/open4x2/FamilyFlags.lean`) and compared line
  by line: no difference on the 153,929
  orbits of `(3, 2)` (`utmost enum 3 2 --list`), nor on 60,000 random tables
  of `(4, 2)`, 30,000 of `(3, 3)`, 20,000 of `(5, 2)` and 20,000 of `(2, 4)`
  **[N]**. That the tests agree on every table is argued in the modules and
  not proved.
- `structure.rs` with `OneInk` moved behind `Pushdown` and `Sustained`: the
  5,328 and 12,333 of section 8.
- `#print axioms`: every test and decider `propext` at most; every soundness
  theorem `propext`, `Classical.choice`, `Quot.sound`.
- `lean/Decidability/FamilySamples.lean`: each test by `decide +kernel` on one
  `(4, 2)` machine.

Not run: any survey; any search over machines beyond the classification and
the probe of the 153.
Nothing was looked up outside the repository.

Files: `lean/Utmost/Reduce.lean`, `lean/Decidability/Reducible.lean`,
`lean/Decidability/M4N2FreeMore.lean`, `examples/structure.rs`,
`decidability/open4x2/spans.py`; and for the families
`lean/Utmost/OneSided.lean`, `Sustained.lean`, `Fenced.lean`,
`Pushdown.lean`, `OneInk.lean`, `examples/family_flags.rs`.

## 10. `Margin`: the tape beyond the input holds finitely many words **[H]**

Added 2026-12-25. One family that takes 79.4% of the core of section 5.

**Setting.** Fix a start configuration. The *input* is the least interval of
cells that holds the head and every non-blank cell. The cells right of it are
the *right margin*; its content is a *word*, read from the input outward,
with the blanks after its last non-blank cell dropped. At the start the word
is empty. The left margin is the mirror image.

**Visits.** The head enters the right margin only by a right-moving
instruction, so in a state of `E_R`, the states such instructions lead to.
What happens from then until it steps back onto the input depends only on
the state `q` and the word `w` out there, since everything beyond `w` is
blank. Call that the *visit* `(q, w)`. It ends in one of three ways:

- it *returns*: the head steps back onto the input in a state `r`, and the
  margin holds a word `w'`;
- it *halts*;
- it does *neither, ever*.

**The set of words.** Let `W_R` be the least set of words with the empty word
in it and, for `w` in it and `q` in `E_R`, the word `w'` of a visit `(q, w)`
that returns. By induction on the run, the right margin holds a word of `W_R`
whenever the head is not in it.

*Statement.* If `W_R` and `W_L` are finite, the machine is decided.

*Argument.* Let `D` bound how far out a returning or halting visit from
`W × E` goes, on either side. A run consists of steps on the input and
visits. If some visit neither returns nor halts, the run never halts.
Otherwise every configuration of the run has the head and all non-blank
cells within `D` cells of the input, so a run on an input of `L` cells that
halts does so within `m · (L + 2D) · n^(L + 2D)` steps: beyond that a
configuration has repeated. Simulation to that bound decides. The halting set
need not be regular: within the input the machine is a linear bounded
automaton.

**The test.** `margin` in `examples/structure.rs` builds `W` from the empty
word and follows each visit until it returns, halts, or is *seen* never to do
either, which is one of:

- a configuration repeats;
- the head stands on a cell it has not visited before, beyond everything
  written, in a state `q` in which it stood on such a cell before, and the
  cells from the innermost cell visited since then up to the head hold what
  the same stretch held then. Then the run from the earlier moment repeats
  shifted outward for ever and never reaches further in **[H]**: its next
  round reads the same symbols in the same states.

The machine passes if on both sides the set closes with at most 64 words of
at most 32 cells and every visit is resolved within 4,096 steps. A machine
that fails may still have finite sets; the bounds matter little (below).
`Fenced` and `BlankKept` are the case `W = {empty}`, and before this section
the tool recognised a visit that never returns only when it ran straight
outward on blanks. Most of the 2.0 million machines taken here write a few
cells past the end of the input and then stay inside, or run away outward in
a cycle that turns back a cell or two on each round.

**Counts** (`cargo run --release --example structure -- 4 2`, 18 s):

| | before | `Margin` | left |
|---|---:|---:|---:|
| four-state core | 2,518,395 | 1,999,873 | **518,522** |
| three-state components of `(4, 2)` in the three-state core (A2) | 1,193,833 | 922,611 | 271,222 |
| core of `(3, 2)` | 3,625 | 2,799 | 826 |

With bounds 8 words, 8 cells, 256 steps the four-state count is 1,916,262;
with 256, 64 and 65,536 it is 2,001,164. So what is left is not left for
want of search: 517,231 machines have, on one side at least, a margin that
does grow without bound or a visit not resolved in 65,536 steps.

**What the tree now uses about three states.** A decider for 1,159 orbits of
`(3, 2)` (826 in its core, 333 with a single instruction in one direction),
which appear as components in 382,219 orbits of `(4, 2)`.

**Checks [N].** All 153 machines of the span-10 list are still in the core,
as are the four free-loop machines and #34. On 400 machines drawn from the
family, 60 random inputs each (up to 12 cells, any head position and state),
every run of 60,000 steps halted (15,554), repeated a configuration (1,126)
or went more than 32 cells past the input (7,320); none of the last kind
halted afterwards, and no halting run used more than 8 cells of margin
(`scratch` script, not kept).

**By the remaining core's direction counts.** Two instructions in the
scarcer direction: 132,296 left of 570,491. Three: 386,226 of 1,947,904.
229,968 are fenced on one side in the sense of 3.2 and 288,554 on neither.
The row of section 7, "two arrivals come back and one or two halt", is down
from 16,638 machines to 1,497.

**In Lean [L]** (2026-12-25). `lean/Utmost/Margin.lean`:
`Margin.family : Family m n`, for any number of states and symbols, with
`Margin.machineDecidedBy : test W D K M = true → MachineDecidedBy M (decide K
D M)`. Axioms: the test `propext`, the decider none, the theorem `propext`,
`Classical.choice`, `Quot.sound`. No step of the argument above failed. What
the Lean statement is, where it is not the statement above:

- *A table, not a finite set.* The theorem is about a machine with two lists
  of words that pass a check (`Closed`, boolean `checkB`): the empty word is
  in the list, and the visit of each word in each entering state halts
  within `K` steps, comes back within `K` steps with a word of the list, or
  has a certificate that it never ends. A machine whose sets are finite but
  one of whose endless visits has no such certificate is in the family above
  and not in the Lean one.
- *One rule for "never".* The certificate is `loopB M a b k`: `a` steps into
  the visit, keep the `k` cells behind the head, the head and everything
  beyond; `b ≥ 1` more steps from there do not go behind those `k` cells and
  end in the same state with the same head, the same cells beyond and the
  same `k` cells behind. The configuration then holds, from a cell at least
  as far out, the zipper it held `b` steps before, so the stretch repeats
  (`never_of_loop`). A repeated configuration is the case "same cell"; the
  shifted repeat on fresh cells is the case where both moments are on a
  fresh cell and `k` reaches back to the innermost cell visited between
  them. The proof needs no shift of the tape: `Rep P c q t`, "`c` holds the
  zipper `t` from the cell `P` outward", is already relative to `P`.
- *The bound.* `(K + 1) · (m · h' · n ^ h' + 1)` steps with `h' = h + 2 D`,
  where `D` bounds the length of the words and not how far out a visit goes:
  the times with the head on the input are counted, at most `K + 1` steps
  apart, and at those every cell further than `D` from the input is blank.
- *The input* is the cells the zipper is given on (head and two lists), fixed
  at time `0`. It never moves, so a visit always begins on the same cell and
  "depends only on the state and the word" needs nothing more
  (`Rep`, `rep_step`).
- *Words* are compared up to blanks at the end, not cut.

The test first runs the search of `structure.rs`, ported step for step and
not proved (`find`), and then checks what it found. Compared with the tool on
each side separately (`examples/margin_flags.rs`,
`decidability/open4x2/MarginFlags.lean`): the 153,929 orbits of `(3, 2)` and
130,000 random tables (60,000 of `(4, 2)`, 30,000 of `(3, 3)`, 20,000 of
`(5, 2)`, 20,000 of `(2, 4)`), no difference **[N]**. Among the random
tables the tool puts 1,918, 6,102, 805 and 5,538 in the case `Margin`.

Kernel time for `decide +kernel` on the test, `(4, 2)` machines of the case:
36 ms on average over 60 drawn at random (the tables have 2 to 63 words, 4
at the median); 0.16 s for a table of 19 words and 1.2 s for one of 63
(`lean/Decidability/MarginSamples.lean`). At the average, the 2.0 million
machines of B7 are about 20 hours of one core.

## 11. `Typed`: margin words of finitely many types **[H]**

Added 2026-12-25. It takes 282,476 of the 518,522 machines section 10 leaves.

A margin can grow without bound and still be felt only through finitely many
of its properties. In `---0LB_1RC1LB_0RA0RD_1LA1LC` the left margin holds
`1^n` or `0 1^n` (first cell nearest the input), and the machine only ever
feels whether `n` is 0, 1 or more. In `---0LB_1RB0RC_1LC1LD_1RB1LA`, one of
the 153, the right margin holds `1^n` and what is felt is `n mod 4`.

**A typing** of the right margin (the left is the mirror image) is a finite
table:

- a finite set of *types*, one of them, `0`, the type of the empty word;
- a partial map `T(x, t)`: the type of the word `x·w` from its first cell
  `x` and the type `t` of the rest `w`, with `T(0, 0) = 0`. So a type is
  computed from the far end of a word inward, and a word is *typed* if `T`
  is defined all the way;
- for each type `t` a set `Ent(t)` of states and, for `q` in it, an *answer*
  `ans(t, q)`: `halts`, `never`, or `returns (r, t')`.

What a typing claims: for every typed word `w` of type `t` and `q` in
`Ent(t)`, the visit `(q, w)` of section 10 ends as `ans(t, q)` says, and if
it returns, the word it leaves is typed, of type `t'`.

**Check 1, consistency.** For each `(x, t)` where `T` is defined and each `q`
in `Ent(T(x, t))`, run the machine on the first cell alone: the cell holds
`x`, the state is `q`, the rest has type `t`. An instruction that moves
toward the input ends the run with `returns (r, T(c, t'))`, where `c` is
what the cell now holds and `t'` the type the rest now has; `T(c, t')` must
be defined. An instruction that moves outward, to a state `r`, is a visit to
the rest: `r` must be in `Ent(t')`, and `ans(t', r)` says whether the run
halts, never ends, or goes on from the cell in a new state with a rest of a
new type. If cell, state and type come round again, the run never ends. The
outcome must be `ans(T(x, t), q)`.

*Lemma 1.* If check 1 passes, then for `w` typed of type `t` and `q` in
`Ent(t)`: if the visit `(q, w)` halts, `ans(t, q) = halts`; if it returns in
state `r` leaving `w'`, then `w'` is typed and `ans(t, q) = returns (r, type
of w')`. So where the answer is `never`, the visit never ends.

*Proof.* Induction on the number of steps of the visit. Write `w = x·v`
(`x = 0` and `v` empty for the empty word). The visit is a run on the first
cell, broken by visits to `v` and to what `v` becomes. Each of those ends in
fewer steps, so the lemma holds for it and it ended as the table says. Hence
the run of check 1 for `(x, type of v, q)` is the actual run, step for step,
and it ends the same way: it cannot come round, because the actual run ends.
Check 1 says its outcome is `ans(t, q)`. ∎

Lemma 1 leaves one thing open: an answer `halts` or `returns` for a visit
that in fact never ends. A machine that runs outward for ever on blanks is
consistent with "every visit returns".

**Check 2, termination.**

- *Anchor.* The answers of type 0 are those of actual runs on the blank
  margin.
- *Depth.* `d(t, q)` is 0 if no run of check 1 for a word of type `t`
  entered in `q` visits the rest; otherwise one more than the largest `d` of
  the visits those runs make; infinite if that recursion does not end. Where
  `d` is finite the visit ends, by induction on `d`.
- *Growth.* Call `(t, q)` *level* if every visit its runs make is level, and
  its run on the empty word leaves a blank on the cell (the largest such set
  of pairs). A level visit that returns leaves a word no longer than it
  found, by induction on its steps.
- *The condition.* In every run of check 1 whose outcome is not `never`,
  each visit of infinite depth comes before any visit that is not level.

*Lemma 2.* If both checks pass, every visit `(q, w)` with `w` typed, `q` in
`Ent`, and an answer other than `never` ends.

*Proof.* Induction on the length of `w`. The empty word is the anchor. For
`w = x·v`, follow the run of check 1, which makes finitely many visits. One
of finite depth ends. One of infinite depth is made while the rest is no
longer than `v`, so shorter than `w`, and ends by induction. ∎

**The two lemmas in Lean [L]** (2026-12-25, `lean/Utmost/Typed.lean`).
`Typed.lemma1` and `Typed.lemma2` are Lemmas 1 and 2, for any
number of states and symbols, about visits followed on the zipper of
`Margin` (`vrun`). Neither needed a repair. How they are stated:

- A table (`Typed.Table`) holds `T` (`step`), `Ent`, the answers, and two
  columns that check 2 needs: `nest`, the depth where it is finite, and
  `level`. The two are taken as given and checked, not computed: any `nest`
  under which the visits of a run have smaller nests will do, and any set
  `level` closed under "the runs make level visits only". The least depth
  and the largest level set are the best choices, and the proof needs
  neither.
- Check 1 is `Consistent M tb F`: `T(0, 0) = 0`, and `comp` (the run on the
  first cell, `F` instructions, then `never` if it comes round within `F`
  more) gives the table's answer for every `(x, t)` and entering state.
  `comp_sound`: an answer of `comp` is the answer of the run however long it
  is followed.
- Lemma 1 (`lemma1`, by `tr_of_l`) is by induction on the number of steps,
  as above. The one device: a visit to the rest is the same visit with one
  more cell behind the head (`vrun_under_*`).
- Check 2 is `Grounded M tb F K`: `anchor` (the visits of the empty word
  that the table says end do end within `K` steps), `depth`, `cond` (the
  condition) and `level`. The length of a word enters as a bound, `Len w ℓ`:
  every cell from the `ℓ`th on is blank. So blanks at the end of a word need
  no care, and "leaves a blank on the cell of the empty word" is the case
  `ℓ = 0` of `level_len`.
- Lemma 2 (`lemma2`) is `ends_of_len` at `ℓ` the length of the list, by
  induction on `ℓ`, with `ends_of_nest` (induction on the nest) for the
  visits of finite depth. Both follow the run on the first cell by one
  lemma (`follow`). The base case is every word of blanks, not the empty
  list alone; it goes through the blank tape, which holds both.

**The family in Lean [L]** (2026-12-25). `Typed.family : Family m n`, for
any number of states and symbols, and under it

    Typed.decided_of_certs : testC D K cL cR M = true →
      MachineDecidedBy M (decideC K cL cR M)

where `cL` and `cR` are what is given for the left and the right side, each a
table of `Margin` or a typing, and `testC` is the check of both. The test
depends on `propext`, the decider on `propext`, the theorem on `propext`,
`Quot.sound` and `Classical.choice`.

- The decision below is `decided_of_sides`. A side (`Side`) is a margin with
  finitely many states and an answer of each state to each entering state
  that is right. A typing that passes both checks is one (`typedSide`), and
  so is a table of `Margin` (`marginSide`), so the two kinds of side mix as
  in the tool. The system (`astep`) has the machine's state, the head, the
  cells given and a state for each margin, `n^h · h · m · sL · sR` states in
  all, and is followed for that many steps.
- One condition is checked that the argument below takes from how the table
  is built ("entered only in states of `Ent`"): the types a margin has
  between visits (type 0 and what the answers to entering states lead to)
  may be entered by every state that enters the side (`Reach`, `reachB`).
  Without it the system could ask a type for an answer it does not have.
- The tool's requirement that every type entered be the type of some first
  cell and rest is not needed: a type that is not has no word.
- The search (`Typed.find`) is a port of the tool's and is not proved. It
  gives a table of `Margin` where that search succeeds and a typing
  otherwise.

Compared with the tool, side by side, right and left apart
(`examples/typed_flags.rs` against `decidability/open4x2/TypedFlags.lean`):
the same letter on both sides of all 153,929 orbits of `(3, 2)` and of
130,000 random tables (60,000 of `(4, 2)`, 30,000 of `(3, 3)`, 20,000 of
`(5, 2)`, 20,000 of `(2, 4)`; seed 20261225). No difference. The 268 machines
of case `Typed` in the `(4, 2)` sample all pass; their typings have 1 to 10
types. The tool walks its table of pairs in the order of a hash map, so the
numbering of types can differ from run to run; nothing was seen to depend on
it.

In the kernel (`decide +kernel`), over 40 of those 268: 1.6 s a machine for
`Typed.test`, which runs the search, and 33 ms a machine for `testC` on a
table and typing written out (`lean/Decidability/TypedSamples.lean` has both
forms). A class proof would want the second.

**From a typing to a decision.** The margin words of section 10 are typed
and entered only in states of `Ent`, because the table is built from the
empty word under every state that can enter. So if each side has a finite
set of words or a typing, a run is followed exactly by a finite system:
state, head position and content of the input, and a word or type for each
margin. On an input of `L` cells it has at most `m · L · n^L · |types| ·
|types|` configurations. Follow it until it halts, meets `never`, or
repeats; the machine halts exactly in the first case. As in section 10
nothing says the halting set is regular.

**What the tool does.** `typing` in `examples/structure.rs` guesses types by
experiment: two words get one type if they answer alike under every sequence
of 2, 3 or 4 entering states (it tries the depths in turn), with at most 64
types. None of that is trusted; the two checks are run on the table it ends
with. `--typing FILE` prints the tables of the machines listed in a file.
A machine that fails may have a typing the experiment did not find.

**Counts** (`cargo run --release --example structure -- 4 2`, 27 s):

| | before | `Typed` | left |
|---|---:|---:|---:|
| four-state core | 518,522 | 282,476 | **236,046** |
| three-state components of `(4, 2)` in the three-state core (A2) | 271,222 | 184,464 | 86,758 |
| core of `(3, 2)` | 826 | 560 | 266 |

The tree now uses a decider for 599 orbits of `(3, 2)` (266 in its core, 333
with a single instruction in one direction).

**The 153.** 21 of the machines of the span-10 list are `Typed`, so this is
the first hand family to take any of them. All 21 are among those whose
example start the certificate search had settled; the 49 it left open
(`4x2-open.md`), the four free-loop machines included, are still in the
core.

**Checks [N].** An independent script read the printed tables of 200
machines drawn from the family and compared them with plain simulation: on
every typed word of up to 9 cells and every entering state (12,347 halting
and 77,518 returning visits, all as the table says; 390 `never`, none ended
in 20,000 steps), and visit by visit along runs from 30 random inputs a
machine (970,153 returning and 188 halting visits as the table says; 268
`never`, none ended). Twelve visits the table said return had not done so in
20,000 steps; the words were 2,500 to 10,000 cells long, and with 3·10^7
steps all twelve returned as the table says. No disagreement.

**The remaining core by the fence of 3.2.** 110,877 fenced on one side,
125,169 on neither. The row of section 7, "two arrivals come back and one or
two halt": 740 machines (16,638 before section 10, 1,497 after it).

## 12. What is left of the core, read from a sample

Added 2026-12-25. 300 machines drawn from the 236,046 **[N]**. For each
side: is the set of margin words finite, and if not, how many states enter
the margin, how many states come back, and how long the words get after 60
of them have been found.

- 284 of the 300 have one finite side and one open side; 16 are open on both.
- On the open side the words are short for their number in about 250: under
  12 cells after 60 words. These are positional counters. The others grow by
  a cell or more a visit.
- The answers depend on the counter. In `---1LB_1RC1LA_1RD0RC_0LB1LA` the
  left margin is entered in `A` or `B`. With `k` ones at the near end
  followed by a blank, `B` returns if `k` is even and `A` if `k` is odd, both
  in `C` leaving `0^k 1`, and each halts in the other case **[H]**. That is
  adding one in binary, with a test on the parity of the low run of ones.
  No typing of section 11 exists for it: the type of the word a visit leaves
  depends on the rest of the word and not only on the type it had.

So the next family is about counters, and section 11 does not reach them
because its answers must give the new type from the old one. A lead, not
carried out: when every return is in one state, the input and the finite
side cannot learn anything from the counter except that it has not halted,
so their requests come round with a period; the counter's own demands
(here: `B` exactly when the low run is even) do not, so such a run halts or
stops visiting. For this machine that is a proof that every run with
infinitely many left visits halts **[H]**: the parity of the low run of
ones of `j` is not eventually periodic in `j`. What a family needs is the
general form: a table showing that the margin is a counter in some base and
that its answers are read by a finite automaton from the near end, after
which a finite control reading an automatic sequence is decided by a
standard construction **[Lit, not looked up]**.

## 13. Free loops, by argument

Added 2026-12-25. What can be said from the table about which machines can
have a free loop (section 6), with the mark of each statement.

1. **No `Margin` machine has one [H].** In a `Margin` machine, whenever the
   head is on the input the margins hold words of the finite sets `W`, of at
   most `D` cells (section 10). A round of a free loop takes `C(n)` to
   `C(n')` with `n' − n` unbounded, and goes on to another round or a halt,
   so from the input of `C(n)` the head comes back to a tape more than `D`
   cells longer. That cannot happen. So the machines that can have a free
   loop are among the 518,522 of section 10, by argument and with no probe.
2. **`Typed` [count, not a proof].** None of the four known loops has a
   typing that the tool finds. I could not prove that none can: a loop that
   never reads the word before its block runs inside one visit to a margin,
   and a typing only constrains how a visit ends. A `Typed` machine is
   decided either way; what is open is whether one could need an exempt set
   in the kernel. If none does, the list is within the 236,046.
3. **A round is many deep trips [H].** Fix `k`. A stay of the head within
   `k` cells of the far end of the written tape is a run on a known word of
   `k` cells followed by blanks. There are `m · 2^k` of those; each halts,
   runs away for ever, or goes further in than `k` after extending the tape
   by a bounded number of cells, at most `c(k)`. So a round that lengthens
   the tape by `n' − n` and does not run away takes more than
   `(n' − n) / c(k)` trips deeper than `k`, for every `k`. A free loop is
   not a local process at the growing end.
4. **The shape of the four known loops [H for the fourth, read from the rules for the others].** Each is
   a marker moving through a block. A cycle is one trip of the head from
   the marker to the growing end and back; it moves the marker `q` cells
   toward that end and lengthens the tape by `g = q − p` cells, so the
   stretch between marker and end shrinks by `p` a cycle, and when it is
   used up `n` cells have become `qn / p`. The remainder of `n` by `p`
   decides what happens there: one class finds the configuration of a new
   round, the others halt or need a cell of the input. For the fourth
   machine `q = 3`, `g = 1`: the kernel's `Free4.round` is
   `L 0 1^(b+2) [C] → L 111 0 1^b [C]`. #2 and #4 have the same ratio
   and #27 has 5 to 3; for those three I read the ratio off the rules of
   `4x2-open.md` and did not recount the cells of a cycle. A cycle costs
   about `n` steps, a round about `n²`.
5. **Not done.** A property of the table that every machine with a free loop
   has and few machines have. Statement 4 is a description of four tables;
   a loop built on a counter instead of a marker is not excluded by anything
   above, and section 12 says counters are what the core is made of.

## 14. The second free class, at a fence

Added 2026-12-25. **Still not settled.** What this session adds to section 7.

**The row is smaller.** "Fenced on a side, two arrivals come back, one or
two halt" held 16,638 machines of the old core. `Margin` leaves 1,497 and
`Typed` 740, by the tool's test of 3.2. By the wider test "the margin on
that side stays blank" (section 10 with `W` the empty word alone) the row is
1,381 machines of the 236,046. Every one has an open margin on the other
side.

**Probe of the row [N].** `open4x2/unary.py` on all 1,381, blocks up to 32
cells in the eight shapes, 40,000 steps a run (45 s): no machine has a
halting run that touches more than five times the cells it started with.
At the same bounds the probe reports each of the four known free loops. So
on these shapes no machine of the row has an exchange that goes round even
once and halts; a two-class machine in the row would have to show only on
longer blocks or other shapes.

**The wall lemma [H].** Take the fence on the left. Suppose every state that
a left-moving instruction leads to has, for a blank, a halt or an
instruction `0R·`. Then:

- a blank cell with the head to its right stays blank, and the head never
  gets to its left again: a move onto it from the right ends in a halt or
  writes a blank and steps back;
- so the nearest blank left of the head only ever moves right, everything
  left of it is dead, and the cells between it and the head are all ones;
- a deep trip left is therefore a walk over ones. Its states come round with
  a period of at most 3, it writes a periodic word, and the state in which
  it meets the wall is fixed by the length of the run of ones modulo that
  period. That is where the residue classes of section 7 come from in these
  machines.

493 of the 1,381 satisfy the hypothesis **[count, by a script over the
list]**. In all 493 three states are reached by left-moving instructions:
one halts on a blank, two have `0R·`, and the fourth state holds the only
instruction that turns a blank into a one and is entered only moving right.

**What the lemma gives, and what it does not.** The machine is then a head
with a unary counter on its left (the run of ones back to the wall) and a
stack on its right. Where the walk left has period 3 and writes a blank
somewhere in its period, the fourth state is stopped by that blank within
three cells of the wall on its way back, so the head works within a bounded
distance of the wall and the wall crosses the block once, in linear time:
no exchange. Where the walk writes only ones, each trip adds one cell and
the arrival state goes round the three, so the halting arrival comes up
within three trips. That covers the walks of period 3 as a sketch
**[H, sketch]**; I did not write out periods 1 and 2, where a state outside
the walk can turn back toward the growing end, and I did not prove that a
counter and a stack tied together in this way cannot multiply in general.

**The other 888** have a returning arrival that walks further left on
blanks before it comes back, so a blank is not a wall for them and the
lemma says nothing.

So for the fenced case the question is now a list of 1,381 machines, none
of which shows an exchange on the probe, with an argument sketched for part
of 493 of them. Without a fence (125,169 machines of the core) section 7,
item 3 stands as it was.

## 15. A plan for the counters, and the route as it stands

Added 2026-12-25. Nothing in this section is proved.

**Why a counter should be decidable.** The margin beyond its first cell,
starting blank, is the margin again. So a margin is one cell, with two
states (its symbol), in front of a copy of itself, and for a counter the
cell passes on at most one request in every visit. Write `F` for the finite
system made of the control, the input and the other side. The first time
the head reaches depth `d + 1` a counter's first `d` cells are in one fixed
pattern (all carried), so the whole configuration at that moment is a
configuration `f_d` of `F` and an entering state. From there to the first
visit of depth `d + 2` the machine runs `F` against a `d`-cell counter for
one full period. If that is the same composition at every level, say
`G_(d+1) = Ψ(G_d)` for maps `G_d` from configurations of `F` to
configurations, halting or looping, then the `G_d` are eventually periodic
in `d`, because there are finitely many such maps, and the run halts exactly
if halting comes up before the period closes. A run that halts reaches
finitely many depths, so this decides it.

**What a family needs.** A table, checked like the one of section 11, that
certifies for a machine: each visit passes on at most one request; the
pattern at the first visit of each depth; and the composition `Ψ`. The
machine of section 12 is the model: there `Ψ` is "run twice, with one visit
of the next cell between". I would start from the 250 in 300 of the sample
that are counters with the other side finite, read twenty of their tables
with `--typing` and `scratch`-style traces, and write the check for the
commonest shape first.

**The route now.**

1. Kernel: as in section 8, plus `free4_decided`, so all four known free
   loops are decided in Lean.
2. Hand families: B1 to B8. Of 9,991,252 strongly connected four-state
   orbits, 236,046 are left (2.4%).
3. `Margin` and `Typed` in Lean are a checker for a finite table and the two
   lemmas of section 11; both are inductions on a run and on a word, with no
   arithmetic. The tables are small: at most 64 words or 64 types. A cell
   moved through them needs one checker and its soundness proof in
   `Utmost`, then a table for each machine, by the scheme of `Cell.lean`,
   or a proof that the search of the tool always ends for the class, which
   I do not have.
4. The 153: 21 are `Typed`, 132 are in the core, the four free loops among
   them.
5. Free loops: section 13. The second free class: section 14.

**Run in this session (2026-12-25), all by me.**

- `cargo run --release --example structure -- 4 2 --core FILE`: the counts
  of sections 10 and 11 (18 s and 27 s), and with other bounds for the
  sensitivity figures; the same for `3 2`; `--list` on the 153 and on the
  four free loops; `--typing` for the checks of section 11.
- `cd lean && lake build`: clean, 52 jobs, after the proof of
  `free4_exempt_settles`; `#print axioms free4_decided`: `propext`,
  `Quot.sound`.
- Scripts in `scratch/` (not kept in the repository): the check of 400
  `Margin` machines against simulation, the check of 200 `Typed` tables
  (6 min), the samples of sections 10 to 12, the list of the fenced row and
  `open4x2/unary.py` over its 1,381 machines (45 s; a first run with larger
  bounds was stopped at ten minutes).
- `cargo test --release`: passes (80 tests). Nothing under `src/` changed,
  only `examples/structure.rs`.

Not run: any dynamic probe over the core or a family of it, other than the
row of 1,381. Nothing was looked up outside the repository.

## 16. `Carry`: a margin whose cells pass a request on in one way **[H]**

Added 2026-12-26. This is the counter family that section 15 planned. The
argument came out simpler than the plan: no pattern at the first visit of a
depth is needed, and the property is read off the table.

**Setting.** One side, the *finite* side, has a finite set of margin words
(section 10) or a typing (section 11). The other side is the *open* margin.
For a given input, write `F` for control, input and finite side together;
`F` has finitely many configurations.

**Cells.** The open margin is a row of cells. A cell is entered from the
inside in some state `q`; call that a *request* `q`. The cell deals with it
by the instructions executed on this cell: a move further out is a request
to the rest of the margin, and the cell *passes on*; the rest comes back in
some state (its *answer*), or halts, or never comes back; in the end the
cell steps inward in some state, which is its own answer, or halts. Two
facts carry the argument:

- what a cell does depends on the request, on what it holds, and on the
  answers it gets, and on nothing else;
- the rest of the margin beyond a cell that has never been entered is
  blank, so it is the whole margin over again.

**Drivers.** A *driver* is a finite system that makes requests and takes
answers: finitely many states; for each state the request it is waiting on;
for each state and answer the next state, or `halt`, or `loop`; and a start,
which is a state, `halt` or `loop`. `D_0` is `F` seen from the open margin:
its states are the configurations of `F` at the moments the head steps into
the margin. `D_(d+1)` is `D_d` together with one more cell, blank at first;
its states are a state of `D_d` waiting on the cell, the symbol the cell
holds, and the state the cell passed on. `D_(d+1)` is computed from `D_d`
and the table, and from nothing else.

*Lemma A.* `D_d` starts with `halt` exactly if the run on this input halts
without entering cell `d + 1` of the open margin, and with `loop` exactly if
it runs for ever without entering it. So the run halts if and only if some
`D_d` starts with `halt`.

*Proof.* `D_d`, followed to its first request, is the run of the machine to
the first time the head enters cell `d + 1`: until then that cell and all
beyond are blank and are not looked at. A run that halts enters finitely
many cells. ∎

*Lemma B.* Say two drivers *behave alike* if from their starts they make the
same requests under every sequence of answers. If `D_i` and `D_j` behave
alike, `i < j`, and none of `D_0, …, D_j` starts with `halt`, the run never
halts.

*Proof.* If `D` and `D'` behave alike, so do `D` with a cell and `D'` with a
cell, because the cell sees only requests and gives only answers. So
`D_(i+k)` and `D_(j+k)` behave alike for every `k`, the starts come round
with period `j − i`, and none is `halt`. Lemma A. ∎

So the procedure "compute `D_0, D_1, …`, each reduced to its behaviour; stop
at a start `halt` (the run halts), a start `loop`, or a behaviour seen
before (it does not)" is correct for every machine with a finite side,
whenever it stops.

**When it must stop: the property.** For a state `q` that can enter a cell,
look at every move outward the cell can make while it deals with `q`,
whatever it held and whatever answers came back. If all of them leave the
same symbol in the cell and go out in the same state, say the cell *passes
`q` on in one way*. (What a cell can hold and what answers can come back
are the least sets closed under the table, starting from a blank cell.)

*Lemma C.* If every request is passed on in at most one way, every `D_d` has
at most as many states as `D_0`.

*Proof.* A state of `D_(d+1)` is a state `s` of `D_d` with the symbol left
and the state passed on, and those two are fixed by the request `s` waits
on. ∎

Drivers with a bounded number of states have finitely many behaviours, so
under the hypothesis of Lemma C the procedure stops on every input, and the
machine is decided.

**The model.** In `---1LB_1RC1LA_1RD0RC_0LB1LA` (section 12) the left margin
is entered in `A` or `B`. On a one, `A` leaves the one and goes out in `B`,
and `B` leaves it and goes out in `A`; on a blank `A` halts and `B` writes a
one and comes back in `C`; the only answer is `C`, which erases the one and
steps in. So `A` and `B` are each passed on in one way. The procedure, on
1,200 inputs of 60 machines of the family, never needed more than 5 levels
or a driver of more than 8 states **[N]**.

**Count** (`cargo run --release --example structure -- 4 2`, 38 s): 57,955
of the 236,046 have a finite side and an open side that passes every
request on in at most one way. That is less than the 250 in 300 that
section 12 called counters: in most of the rest a request can be passed on
in two ways (see below).

**Boundedly many ways.** Lemma C needs less. Call a *way* for `q` a pair
(symbol left, state gone out in) that the cell can produce while it deals
with `q`, and a *chain* a way for `q`, then a way for the state that went
out, and so on.

*Lemma C′.* If the number of chains of length `d` from any state is at most
`B` for every `d`, every `D_d` has at most `B` times as many states as
`D_0`.

*Proof.* A state of `D_d` is a state of `D_0` with what cells 1 to `d` left
and passed on, which is a chain of length `d` from its request. ∎

Chains stay bounded in number exactly if every state that some chain leads
back to has a single way that can be continued for ever; a state met at
most once on a chain may have several. That is the test `carry` in
`examples/structure.rs`, and it is a property of the table: no search, no
bound, no simulation.

**Counts with Lemma C′** (38 s):

| | before | `Carry` | left |
|---|---:|---:|---:|
| four-state core | 236,046 | 114,454 | **121,592** |
| three-state components of `(4, 2)` in the three-state core (A2) | 86,758 | 56,533 | 30,225 |
| core of `(3, 2)` | 266 | 173 | 93 |

The tree now uses a decider for 426 orbits of `(3, 2)` (93 in its core, 333
with a single instruction in one direction).

**The 153 and the 49.** 26 of the 153 are `Carry` (with the 21 of section
11, 47 are now in hand families and 106 in the core). Of the 49 that the
certificate search left open, 15 are `Carry`: #9, #19, #22, #24, #25, #29,
#33, #38 to #41, #43 to #45 and #48. All 15 are in the group of 18 that
`4x2-open.md` classified by hand as counters; the family was built from one
machine outside that list, so this is a check of both. The other three
counters (#18, #47, #49), the 15 integer multipliers, the 13 rational
multipliers with fuel and the three free loops are in the core, as is the
fourth free loop.

**Checks [N].** The procedure of Lemma B, written independently of the tool
(`scratch/levels.py`), against plain simulation: 300 machines with a single
way and 30 random inputs each (up to 8 cells): 5,178 verdicts "halts", all
confirmed by a run that halts; 3,702 "never", none halted in 300,000 steps;
at most 7 levels and drivers of at most 6 states. 200 machines of the wider
family, 25 inputs each: 2,890 and 2,110, at most 6 levels and 12 states. No
disagreement, and no input on which the procedure did not stop.

**Outside the family the procedure also stops [N].** On 53 machines of the
remaining core that have one finite side, 6 small inputs each, it gave a
verdict within 14 levels every time (155 halt, 163 never, all agreeing with
simulation). Lemmas A and B hold for them; what is missing is a reason why
the drivers stay small. In those machines a request can be passed on in two
ways for ever, so chains are many, but the drivers that occur merge most of
them. A proof would type the pending cells from the near end, as section 11
types the far end.

**Three machines that differ in kind [H, from the tables].**

- `---1LB_1RC1LA_1RD0RC_0LB1LA`, the model: two requests, `A` and `B`, each
  handed on as the other over a one; a single answer, `C`. The control
  learns nothing from the counter but that it has not halted.
- `---0LB_1RC1LB_1RA1RD_0LB0RC`, #19 of the 49: one request, `B`, handed on
  as `B` over a one (`B1 = 1LB`) and turned at the first blank
  (`B0 = 1RC`). It comes back as `C` or as `D`, so here the counter does
  tell the control something, and Lemma C does not care: the bound is on
  the ways out, not on the answers.
- `---0LB_1RB0RC_1LD0RB_1LA1LA`: `A` has two ways, (blank, `B`) and
  (one, `D`); `D` hands on as `A`; `B` is never handed on. So chains run
  `A, D, A, D, …` with at most one turn into `B` at the end: two chains of
  each length, which is Lemma C′ with `B = 2` and not Lemma C.

**Blocks.** Nothing in Lemmas A to C′ uses that a cell is one tape cell.
Cut the margin into blocks of `k` cells and read "cell" as "block": a
request enters the near end of a block, a way is what the block is left
holding and the state that leaves its far end. Some machines have
boundedly many chains of blocks and not of cells; their counters keep a
digit on two or three cells. The tool tries `k = 1, 2, 3`.

**Counts with blocks** (34 s), replacing the table above:

| | before | `Carry` | left |
|---|---:|---:|---:|
| four-state core | 236,046 | 121,885 | **114,161** |
| three-state components of `(4, 2)` in the three-state core (A2) | 86,758 | 59,133 | 27,625 |
| core of `(3, 2)` | 266 | 181 | 85 |

114,454 of the 121,885 pass with single cells. The tree uses a decider for
418 orbits of `(3, 2)` (85 and 333). Of the 153, 27 are `Carry`, 21 `Typed`
and 105 in the core; of the 49, still 15 and 34. The procedure against
simulation on 80 of the machines that need blocks, 20 inputs each: 796
"halts" confirmed, 784 "never" with no halt in 300,000 steps, at most 5
levels **[N]**.

**In Lean [L]** (2026-12-25). `lean/Utmost/Carry.lean`, with blocks of any
number of cells:

    Carry.machineDecidedByJ : Carry.testJ js M = true →
      MachineDecidedBy M (Carry.decideJ js M)

for any number of states and symbols and any list `js` of block sizes, each
a number of cells less one. `Carry.test`, `Carry.decide` and `Carry.family`
are `js = [0]`, single cells; `Carry.testB`, `Carry.decideB` and
`Carry.blocks` are `js = [0, 1, 2]`, blocks of one, two or three cells, as
the tool tries. Under them

    Carry.decided_of_certs : testC j D K a p cL C M = true →
      MachineDecidedBy M (decideC j K a p G cL C M)

where `cL` is what `Typed` is given for the left side (a table of `Margin`
or a typing), `C` holds the tables of the right margin in blocks of `j + 1`
cells, and `a`, `p` say where the numbers of chains repeat. `testJ` runs the
searches and tries the machine and its mirror image, first with a table of
`Margin` for the other side and then with what `Typed.find` gives; for each
it asks that the open margin pass for one of the sizes. The tests and the
deciders depend on `propext` and `Quot.sound`, the theorems on
`Classical.choice` as well.

- **A gap in the argument above, and its repair.** Lemma B takes "behave
  alike" under *every* sequence of answers, and Lemmas C and C′ count the
  states of a driver that are met under the answers that *can* come back.
  The two do not fit: under an answer that cannot come back a cell makes
  moves that are not among its ways (in the model, a cell dealing with `A`
  that was answered `B` would go out again in `A`, and the one way of `A`
  goes out in `B`), so a driver has
  behaviours that the count does not bound, and "boundedly many states,
  hence finitely many behaviours, hence the procedure stops" does not follow
  as written. In Lean two exits behave alike if they do under the answers of
  the table `back` (`Bisim`). Then Lemma B needs what the hand proof did not:
  that a block only ever gives the blocks before it answers of `back`, and
  only deals with requests at places of the tables. That is `cong`, and it
  is where the closure of the tables (`Closed`) is used. The conclusion of
  section 16 stands.
- **Blocks are one proof, not a reading.** The paragraph *Blocks* above says
  to read "cell" as "block". In Lean the tables are of a block from the
  start: `held` lists what a block can hold, `seen q` the places of the head
  in a block dealing with `q` (state, cells before the head, cell under it,
  cells after it), `ways q` the pairs (block left, state gone out in).
  `Closed` has two clauses more than a cell needs, for the moves inside a
  block (`inR`, `inL`), and `cong_fin` two cases more. The size of the block
  is in no table and in no clause of `Closed`. It enters twice: the test
  asks that the blank block of `j + 1` cells be in `held`, and level `d` is
  the cells given and `d (j + 1)` blank cells (`lev`). A single cell is
  `j = 0`.
- **The tables are checked, not built.** `Closed` asks that the four tables
  be closed under the instructions, not that they be least. The search
  `findC` gives the least ones and is not proved. It works by rounds; a
  round follows the instructions inside a block from every place the tables
  so far let the head enter it.
- **Boundedly many chains.** The tool's test (every state that recurs has a
  single way to a live state) is replaced by a computation: the numbers of
  chains of length `d` by last state are a linear recurrence `V`, and the
  test is `V a = V (a + p)` with `a = 2m + 2` and `p` the least common
  multiple of `1, …, m` (`boundB`, `ch_le`). The two agreed on every machine
  tried (below).
- **Levels and drivers.** There is no type of drivers and no `push`. Level
  `d` is one system (`xstep`) on the cells given and `d` more blocks, with
  the left margin as a side and an exit on the right; "one more block" is
  `snocs`. Lemma A is `out_halt_of_halts`, Lemma B `never_of_sim`.
- **Why the procedure stops.** Not by Moore's bound. The states the exit of
  level `d` can be in (`Cd`: an exit of the cells given, then `d` blocks
  each left by a way of the request the one before was dealing with) are
  named by the cells given, the state of the left margin, the place of a
  chain in the list of chains, and the state: fewer than
  `K = n^h · sL · B · m` names, whatever `d` (`exists_names`; a state may be
  reached by more than one chain, and the name is by one that is chosen,
  not computed). A level has a table of what each name does under each
  answer; there are at most `(K + 3)^(Km + 1)` tables; two levels with the
  same table behave alike (`deep_halt`). The decider compares each exit with
  the earlier ones by searching for a closed list of pairs and checking it
  (`check`, `bisimB`), so it stops no later than the hand procedure would,
  while the list fits the fuel of the search (4,096 pairs); the bound is
  only what makes it total.
- **The bound is not worked out.** It is a tower in the number of cells
  given, and the first version computed it before the first level, which
  took 5 s on 18 cells. `dec` now goes on while the level has fewer binary
  digits than a power of two above the bound, by well-founded recursion, and
  never forms the number. The end of a run of a level is found at the first
  state that repeats (`outF`, by keeping a state and doubling how long it is
  kept) and not after as many steps as the system has states. Before that
  change a run of the check below on tapes of up to 24 cells did not finish
  in a minute; after it, 600 decisions on tapes of up to 100 cells, each
  with a run of 200,000 steps beside it, take 1.1 s.

Compared with the tool, side by side (`examples/carry_flags.rs` against
`decidability/open4x2/CarryFlags.lean`, the latter compiled): the two
letters of section 11, six flags saying that the right side and the left
pass requests on in boundedly many ways with blocks of one, two and three
cells, the test with single cells and the test with blocks. No difference in
any field on all 153,929 orbits of `(3, 2)` (153,065 pass with single cells,
153,259 with blocks), on 60,000 random tables of `(4, 2)` (seed 20261225;
55,792 and 56,900), or on the tool's 121,885 machines of this case (114,454
with single cells, all 121,885 with blocks). On the 91,814 orbits that the
seventeen routes of section 22 leave, `Carry.testB` takes 4,729, which are
exactly the machines of the tool's list among them, and leaves 87,085 (a
count; the route is not wired). The deciders against a run of 200,000
steps **[N]**: `Carry.decideB` on 60 of the 4,729, 20 random inputs each
from any state, on up to 8 cells (778 "halts", 422 "never"), up to 24 cells
(916 and 284) and, 10 inputs each, up to 100 cells (507 and 93);
`Carry.decide` on 40 of the 114,454, 20 inputs each, on up to 8 cells (416
and 384) and up to 60 (561 and 239). No disagreement.

In the kernel (`decide +kernel`): `Carry.test` on those 40, 0.7 s a machine
on average (median 0.5 s, at most 4.0 s); `Carry.testB` on 41 of the 4,729,
2.0 s on average (median 1.7 s, at most 13.4 s, for a machine whose finite
side needs a typing; the next takes 4.5 s). Both run the searches, the
second for up to three sizes on each side. For the model, `testC` on tables
written out takes about 0.03 s (`lean/Decidability/CarrySamples.lean` has
both forms, three more machines with single cells and three that need
blocks of two or three). A class proof would want tables written out.

## 17. What is left after `Carry`

Added 2026-12-26. 114,161 strongly connected four-state machines. Among
them are the four free loops and 34 of the 49 machines of `4x2-open.md`
(three of the free loops are among the 49), so 35 machines with a hand
analysis; without them 114,126.

**A sample of 240, by the open margin [N].**

| Kind | of 240 |
|---|---:|
| counters: few cells for many visits, visits that stay near the input | 144 |
| long words, visits that stay near the input | 34 |
| long words, visits that go to the far end | 42 |
| short words, visits that go to the far end | 7 |
| open on both sides | 13 |

- **The counters (60%) are not finished.** In all 144 the chains of section
  16 are unbounded in number: a request is handed on over a blank and over
  a one in different ways, so what the cells held when the request went
  down is part of the state of `D_d`. The halting runs of such a machine do
  not seem to go deep with many distinct patterns; in the example I read,
  `0LB1LB_1RC1LA_1RD---_1RB0RD`, the left margin is made of pairs `00` and
  `11`, and a request reaches depth `2k` only when all `k` pairs are `11`.
  The least sets of section 16 do not see that. What is needed is the set
  of patterns that cells 1 to `d` can hold at the moment a request passes
  cell `d`, as an invariant computed from the table; if it has boundedly
  many members of each length, Lemma C′ applies with it in place of the
  chains.
- **Long words with deep visits (17%)** are the multipliers and sweepers:
  the 28 multipliers of `4x2-open.md` and the free loops are of this kind.
  Lemmas A and B hold, but on the example starts of the multipliers the
  procedure had not stopped after 60 levels, with drivers that grow by a
  state or two a level: those runs halt far out. Nothing here bounds them.
- **Open on both sides (5%)**: section 16 needs one finite side.

## 18. The second free class: the wall lemma for every period

Added 2026-12-26. **Still not settled**, but the walled part of the fenced
row is now argued for all periods. No machine with two classes that both
restart free came up in sections 16 and 17.

**The row after `Carry`.** By the wide test of section 14, "one margin stays
blank, two arrivals come back, one or two halt": 564 machines of the
114,161 (1,381 before `Carry`). 195 satisfy the wall hypothesis and 369 do
not. The walk left over ones has period 3 in 41 of the 195, period 2 in 54,
period 1 in 32, both in 11, and in 57 no walk goes deep at all
**[count, script]**.

**Setting** (fence on the left; hypothesis of section 14). The blank
nearest the head on its left is the *wall*; the cells between it and the
head are ones; the wall only moves right; a blank becomes a one only when
the head has just moved right onto it.

**Three facts, for any period [H].**

1. *A trip left is shallow or goes to the wall.* Going left the head is in
   one of at most three states and reads ones. If an instruction for a one
   turns it right within the first three cells, the trip is shallow. If
   not, the states come round, and the trip ends at the wall, having
   written an eventually periodic word over the whole run of ones; it meets
   the wall in a state fixed by the length of the run modulo the period,
   and halts there or steps back.
2. *After a trip to the wall the left part is one periodic word.* Whatever
   was between wall and head before is overwritten. So at every moment
   after the head has first reached the far end of the tape, the tape right
   of the wall is: what the head has written on its way right since the
   last such trip; then the unread rest of the last periodic word; then
   blanks.
3. *The way right is a finite process on a periodic word.* It reads a
   periodic word, makes shallow turns, sometimes leaves a blank behind
   (which moves the wall up and forgets everything before it), and
   sometimes goes back to the wall, which by 1 and 2 puts a fresh periodic
   word behind it and a state fixed by a residue. So where it stands after
   `a` cells is fixed by its state at the wall and by `a` modulo a constant
   `M`.

**Consequence [H, sketch: fact 3 is stated, not proved step by step].** Call
a *pass* the stretch from one arrival at the far end to the next. At the
start of a pass the configuration is given by a state, a bounded stretch of
tape, and the length `L` from wall to far end, of which only `L mod M`
matters once `L` is large. A pass changes `L` by a bounded amount. So the
passes are the steps of a finite system: from any configuration the run
halts within a bounded number of passes, or never, or `L` shrinks to
nothing and the run goes on at the far end alone, which is a local process.
An exchange with a restart needs the block it has made to be read again;
here it lies left of the wall and is dead. So a walled machine has no
free loop, with one class or two, and is decided. This covers periods 1, 2
and 3 alike; the case of period 3 in section 14 is a special case, and
what I was missing there for periods 1 and 2 (a state outside the walk
that turns back toward the far end) is the shallow turn of fact 1.

The hypothesis is a property of the table, so this would be a family if
fact 3 is written out: 2,672 of the 114,161 satisfy it on one side
**[count]**. I have not put it in the tree.

**The other 369 fenced machines of the row.** A returning arrival writes a
blank and goes on left before it comes back, so a blank does not stop the
head and the left of the head is not a run of ones. They are fenced, so
the margin on that side is trivial; all of the difficulty is in the open
margin, and by section 17 that is a counter in most of them. They need the
invariant of section 17, not a statement about fences.

**The unfenced machines** (57,792 of the 114,161 by the test of 3.2). The
classes of a leftover are not told apart at an end, so nothing in sections
7, 14 or 18 applies. Two things would: the counter invariant of section
17, which would remove most of them without saying anything about
exchanges; and, for the machines with long words and deep visits (about a
sixth of the sample), a proof that an exchange is a marker and a growing
end as in section 13, item 4, after which the classes are the states in
which the marker can meet the end. I have neither.

**Run on 2026-12-26, all by me.** `cargo run --release --example structure
-- 4 2 --core FILE` for each version of `carry` (31 to 38 s) and `3 2`;
`--list` on the 153, the 49 and the four free loops; `cargo test --release`
(88 tests pass after merging `main`; nothing under `src/` or `lean/`
changed).
Scripts in `scratch/`, not kept: `levels.py`, the procedure of section 16
against simulation (580 machines in all, under 3 minutes each run; one run
over machines outside the family was stopped and redone with small bounds);
the samples of sections 16 to 18; the procedure on the example starts of
the 34 machines of the 49 that are left. No dynamic probe over the core.
Nothing was looked up outside the repository.

## 19. `Carry` for whoever formalises it

Added 2026-12-25. Section 16 restated so that each line is a definition or
a statement to prove. Take the open margin on the left; mirror otherwise.
`m` states, `n` symbols, as in `Utmost.TM m n`.

**19.1 Half-tape.** A margin content is `x : List (Fin n)`, nearest cell
first, blank beyond. A *visit* `(q, x)` starts the machine in state `q` on
the first cell of `x` and runs until the head steps right off that cell.
`Visit q x res` is a relation with `res` one of `returns r x'`, `halts`,
`never`. It is a relation and not a function because `never` is not
computed; only its functionality (at most one `res`, and at least one
classically) is used.

**19.2 First-cell decomposition** (shared with `Typed`, Lemma 1 of section
11). For `x = c :: y` (take `c = 0`, `y = []` when `x = []`) the visit
`(q, x)` is the following loop on a pair (state `s`, symbol `c`), started
at `(q, c)`:

- `δ(s, c) = halt`: `halts`;
- `δ(s, c) = step w R r`: `returns r (w :: y)`;
- `δ(s, c) = step w L q'`: take `Visit q' y res'`. If `res'` is `halts` or
  `never`, so is the visit; if `returns r' y'`, go on from `(r', w)` with
  `y := y'`.

Lemma `visit_cons`: `Visit q (c :: y) res` holds iff that loop yields
`res`, with `never` also when the loop does not end. Proof: unfold the run
at the times the head is on the first cell.

**19.3 Drivers.** `Outcome S := halt | loop | wait (s : S)`. A driver is
`S : Type` (finite), `req : S → Fin m`, `next : S → Fin m → Outcome S`,
`start : Outcome S`. `Halts D o x` is the least predicate with

- `Halts D halt x`;
- `Visit (req s) x halts → Halts D (wait s) x`;
- `Visit (req s) x (returns r x') → Halts D (next s r) x' →
  Halts D (wait s) x`.

Nothing makes `loop` halt. The link to the machine is a separate lemma that
belongs with `Margin` and `Typed`: for a machine whose right side has a
finite table and for every start configuration, there is a driver `D_0`
with `S` the configurations of control, input and right side at the moments
the head steps into the left margin, such that the machine halts iff
`Halts D_0 D_0.start []`. `next` runs the finite system until it halts
(`halt`), repeats a configuration or meets a `never` of the right side
(`loop`), or steps left again (`wait`).

**19.4 One more cell.** `push D` has `S' := S × Fin n × Fin m` (the state
waiting, the symbol the cell is left holding, the state passed on). With
`cell (s, c, t)` the following function, total by a fuel of
`|S| · n · m + 1` (past the fuel a triple has repeated, so return `loop`):

- `δ(t, c) = halt`: `halt`;
- `δ(t, c) = step w L q'`: `wait (s, w, q')`;
- `δ(t, c) = step w R r`: by `next s r`: `halt` and `loop` as they are;
  `wait s₂` gives `cell (s₂, w, req s₂)`.

Then `(push D).req (s, w, q') = q'`, `(push D).next (s, w, q') r' =
cell (s, w, r')`, and `(push D).start` is `D.start` if that is `halt` or
`loop`, and `cell (s, 0, req s)` if it is `wait s`.

Lemma `push_halts` (self-similarity): for all `s`, `c`, `y`,
`Halts D (wait s) (c :: y) ↔ Halts (push D) (cell (s, c, req s)) y`.
Proof: each direction by induction on the derivation, using `visit_cons`;
the loop of 19.2 and the function `cell` take the same steps. Corollary:
`Halts D D.start [] ↔ Halts (push D) (push D).start []`, because `[]` and
`[0]` are the same content.

**19.5 Lemma A.** `Halts D D.start [] ↔ ∃ d, (push^[d] D).start = halt`.
Right to left is the corollary `d` times. Left to right: index `Halts` by
the number `k` of machine steps its visits take in all; show that if
`D.start ≠ halt` then `push D` halts with an index smaller than `k` (a
visit that is passed on spends a step on the first cell); induct on `k`.

**19.6 Lemma B.** Let `≈` be the largest relation on outcomes of two
drivers with `halt ≈ halt`, `loop ≈ loop`, and `wait s ≈ wait s'` only if
`req s = req s'` and `next s r ≈ next s' r` for all `r`. Write `D ≈ D'` for
`D.start ≈ D'.start`. Then (i) `D ≈ D' → push D ≈ push D'`, by showing
that `cell (s, c, t) ≈ cell (s', c, t)` whenever `wait s ≈ wait s'`
(induction on the fuel, then coinduction on the relation "same `c`, same
`q'`, related first components"); (ii) so `push^[i] D ≈ push^[j] D` gives
`push^[i+k] D ≈ push^[j+k] D`, and `≈` preserves `start = halt`; (iii) with
Lemma A: if `push^[i] D ≈ push^[j] D`, `i < j`, and no `push^[d] D` with
`d < j` starts with `halt`, then `¬ Halts D D.start []`.

**19.7 Lemma C′ and the decision.** `ways q` is the finite set of pairs
`(w, q')` computed by `carry`: the least sets `held ⊆ Fin n`,
`back q ⊆ Fin m`, `ways q` with `0 ∈ held` and, for `q` a target of a left
move and the loop of 19.2 started at `(q, c)`, `c ∈ held`, continued after
a left move `step w L q'` from every `(r', w)` with `r' ∈ back q'`: each
left move puts `(w, q')` in `ways q`, each right move `step w R r` puts
`r` in `back q` and `w` in `held`. Soundness lemma: the reachable states
of `push^[d] D` are of the form `(s, chain)` with `chain` a path of length
`d` in the graph `q → q'` labelled `w` for `(w, q') ∈ ways q`, starting at
`req s`; proved with the invariant "every cell ever entered holds a symbol
of `held`, and every visit `(q, ·)` that returns does so in `back q`".
If paths of each length from each state number at most `B`, the reachable
part of every `push^[d] D` has at most `B · |S|` states. Drivers with at
most `K` reachable states have finitely many classes under `≈` (two of
them with equal unfoldings to depth `2K` are related: Moore's bound on the
disjoint union), so some `i < j` as in Lemma B exist unless a start is
`halt` or `loop` first, and the search for them is the decision procedure.

The case `B = 1` needs none of the last paragraph's machinery: there the
reachable states of `push D` inject into `S` by forgetting `(w, q')`, so
every level is a driver on `S` itself, levels can be compared by equality,
and the pigeonhole is on the finite type of such drivers. 57,955 of the
121,885 machines of the family are of that kind, so it is the place to
start. Blocks of `k` cells: replace `Fin n` by `Fin n ^ k` and the loop of
19.2 by a run on `k` cells; nothing else changes.

## 20. The pattern invariant for two-way counters: it does not exist as stated

Added 2026-12-26. Section 17 proposed to bound the patterns that cells 1 to
`d` can hold when a request passes cell `d`, so that Lemma C′ would apply.
**The patterns are not bounded in number**, so that route is closed; what
would work instead is at the end.

**Three machines [N, each by listing the patterns over the first 400 margin
words reachable from blank under every entering state].**

| Machine, side | patterns of length 1, 2, 3, … |
|---|---|
| `0LB1LB_1RC1LA_1RD---_1RB0RD`, left | 3, 4, 5, 6, 7, 8, 9, 10, … |
| `0LB0RC_1RA1LC_1RA0LD_1LA---`, left | 4, 6, 10, 15, 21, 28, 37, 45, … |
| `---0LB_1LA0RC_1LD1RB_0RB1LD`, right | 3, 5, 8, 12, 17, 24, 33, 45, 61, 82, … |

In the first the patterns of length `d` are `1^d` and the `d` words with a
single blank: linear growth. In the second the growth is quadratic and in
the third faster. So in none of them is the number bounded, and no
invariant on patterns can make it so.

**Why the first is still easy [H, for the instructions; N for the claim on
inputs].** `A` is handed on as `B` over either symbol and `B` as `A` over a
one. A pattern with a blank is doomed: when the answer comes back, `D`
erases the ones on its way in, writes a one at the blank and answers `B`;
the cell before hands `A` out again, which now meets an erased cell, comes
back as `C` onto a one, and `C1` is the halt. So the patterns differ, but
all those with a blank behave alike: they halt. On every input of up to 7
cells (6,152 of them) the procedure of section 16 stops within 3 levels
with drivers of at most 3 states after merging.

**The second is not easy.** On inputs of 7 cells it needs up to 10 levels
and 19 states after merging, and both grow with the input.

**What would work.** The bound that matters is on the *behaviours* of
pending patterns and not on the patterns. Two things stand in the way of a
table for it:

1. a pattern's behaviour is decided by the answer travelling back in
   through the cells, and that trip can hand requests out again into cells
   it has just changed (as in the first machine), so it is not one pass
   over the pattern. A summary that stops at the first such request (I
   tried this on paper) calls every one of these patterns alive and bounds
   nothing;
2. between two requests at depth `d` the first `d` cells go through their
   idle contents, which for a counter are all `2^d` of them. A typing from
   the near end in the manner of section 11 would have to type those too,
   and they do not have finitely many behaviours.

So the honest statement is that Lemmas A and B give a correct procedure for
every machine with a finite side, it stopped on every input I gave it for
machines of this kind, and I have no proof that it always stops outside
`Carry`. The kinds left are as in section 17; nothing has changed in the
counts since section 16.

## 21. The certificate search on a sample of the core

Added 2026-12-25. A probe, not a survey: how much of the core of 114,161
(section 17) does the ordinary per-machine search (`utmost rank`, closed set
and rank, the method of the `(2, 3)` table) already decide?

- 400 machines drawn at random (seed 20261225), 20 s a machine: 388 get a
  certificate. With 150 s on the twelve left, two more do; nine end as "no
  rank" and one still times out. One of the twelve is on the span-10 list.
- 4,000 machines drawn at random (seed 4242), 30 s a machine on a loaded box:
  3,859 get a certificate, 109 time out, 30 have a closed set and no rank, 2
  have no closed set. The 141 are in
  `decidability/data/4x2-core-sample4000-no-certificate.tsv`.
- The certificates of the 3,859 take 8.3 MB as text, 2.1 KB a machine with a
  heavy tail (median under 400 bytes); the `(2, 3)` store is 0.55 KB a
  machine.

So about 97% of the core is within reach of the method that decides
`(2, 3)`, at roughly five times that table's size if every core machine went
in as a certificate, and what the search leaves is of the order of 3,000 to
4,000 machines. Those, not the 114,161, are the docket of the cell: the
families of sections 10, 11 and 16 matter for it as explanations and as a
way to keep the table small, and the machines that decide whether the cell
closes are the ones no certificate reaches.


## 22. One theorem, and the core it leaves **[L]**, counted **[C]**

Added 2026-12-25.

**The theorem** (`lean/Decidability/M4N2/Core.lean`). `routes` is a fixed
list of twelve tests with their deciders: the five of section 3 in the order
of the tree (`one-sided`, `fenced`, `one-ink`, `pushdown`, `sustained-3`),
then every other family in Lean that is read off the table and stated for
any class (`frontier`, `absorb`, `first-visit`, and the windows `window-cell`,
`window-1`, `window-2`, `window-3` of `Utmost/Window.lean`). `Core M` says
that all states of `M` reach each other, `M` has a halting transition, and
no route accepts `M`.

    theorem decidedBy_of_core (d3 : TM 3 2 → Fin 3 → Tape 2 → Bool) (h3 : DecidedBy d3)
        (c4 : TM 4 2 → Fin 4 → Tape 2 → Bool)
        (h4 : ∀ M : TM 4 2, Core M → MachineDecidedBy M (c4 M)) :
        DecidedBy (decide d3 h3 c4)

The decider cuts a machine with a closed set of states, lets the first route
that accepts a machine answer, and asks `c4` otherwise. It is built from
routes (`Utmost/Route.lean`), which carry no proof, and depends on `propext`
and `Quot.sound`; the theorem on those and `Classical.choice`.
`decidedBy_of_cores` assumes the three-state core, by the same routes, in
place of `(3, 2)`. The proof of the smaller class is an argument of the
decider (`reduceDecide` in `Utmost/Reduce.lean` is written so), so a decider
with a theorem for `(3, 2)` plugged in lists the axioms of that theorem.

**The count.** `family_flags --connected 4 2` lists the 9,991,252 orbit
representatives with a halting transition and a strongly connected state
graph, each with the tool's letters for B1 to B6, and reproduces every row
B1 to B6 of section 0. `lake exe cores 4 2` (`lean/Cores.lean`) runs the
tests of `routes`, compiled from the Lean definitions, on that list.

| | Orbits |
|---|---:|
| Strongly connected, with a halting transition | 9,991,252 |
| The five routes of section 3 take, in the order of the tree | 3,973,972 + 1,034,001 + 49,728 + 810,760 + 1,569,289 |
| … and leave | 2,553,502 |
| `frontier`, `absorb`, `first-visit` take | 0 |
| `window-cell` takes | 5,474 |
| `window-1` takes | 205,476 |
| **Left by the first ten routes** (exact) | **2,342,552** |
| `window-2` takes (from a sample) | about 834,000 |
| `window-3` takes (from a sample) | about 342,000 |
| **`Core`: left by all twelve** (from a sample) | **about 1,167,000**, ± 11,000 (two standard errors) |

- **The five tests are the tool's.** On every one of the 9,991,252 machines
  the five Lean letters equal the tool's five, so B1 to B5 are the same
  counts. This is the comparison of section 9 made on the whole class
  instead of on samples.
- **Why 2,553,502 and not 2,518,395.** The tool takes `OneTurn` (B6, 35,107)
  before its core, on the literature; there is no such route in Lean.
  2,518,395 + 35,107 = 2,553,502.
- **`frontier`, `absorb` and `first-visit` take nothing, for a reason.** A
  machine that never moves left twice in a row has no cycle that moves left
  on balance, so it is one-sided. A machine whose sides both soak up the
  head is fenced (the first way to pass in `Utmost/Fenced.lean`). With two
  symbols, a machine that turns right only on cells it has not visited
  either has a right move that writes `1`, and then no state a left move
  leads to has a right move, so with all states reaching each other it moves
  one way only; or every right move writes a blank, and it is pushdown.
- **The windows take what `Margin` and `Typed` take.** Of the 210,950
  machines `window-cell` and `window-1` take, 5,164 are `OneTurn` and the
  other 205,786 are all in B7 or B8: none is in the tool's core of 236,046.
  Of the 2,342,552 left by ten routes, 29,943 are `OneTurn`.
- **`window-2` and `window-3` are estimated.** They cost the compiled test
  about 3 ms and 20 ms a machine, which is some two and a half hours for the
  class on this machine, so they were run on every fiftieth machine of the
  2,553,502 (51,070 machines): 16,718 first accepted by `window-2`, 6,850 by
  `window-3`, 23,377 by no route. That is 49.8% of what ten routes leave,
  with a standard error of 0.23 points. Of the tool's 2,518,395 the twelve
  routes leave about 1,142,000 by the same sample, the 236,046 of the tool's
  core among them; so the windows already decide in Lean about 1,376,000 of
  the 2,282,349 machines of B7 and B8, six in ten.
- **The tool's core is almost untouched.** On every twentieth machine of the
  236,046 (11,803 machines) `window-2` accepts none and `window-3` one,
  `0LA0LB_1LC---_1RC0RD_0RC0RA`. It is decided in the kernel
  (`Decidability.M4N2.windowed_decided`, `windowed_not_core`). So a few
  dozen machines of the open core, at a guess, are already decided by a
  window of radius 3; the exact list is a run of a quarter to half an hour
  on ten processes, not made.

For `(3, 2)` the same routes, all twelve, exactly: of 34,904 strongly
connected orbits the five leave 3,958, the windows take 50, 576, 1,206 and
255, and 1,871 are left. That is the three-state core of
`decidedBy_of_cores`.

**Run for this section** (2026-12-25): `family_flags --connected 4 2` (12 s);
`cores 4 2 5` on the whole list in ten processes (7.5 min); `cores 4 2 10`
on the 2,553,502 (6 min); `cores 4 2 12` on the two samples (3.5 min);
`structure 4 2 --core` for the tool's core (35 s); `cores 3 2` on the list
of `(3, 2)` (45 s). The lists are not kept in the repository.

**`DeadHalt` as a route** (added 2026-12-25, later the same day).
`lean/Utmost/DeadHalt.lean` has the family of section 23.4 for any class,
and `routes` has it at depth 20 as its sixth entry, `dead-halt-20`, after the
five of section 3 and before the others, so the list has thirteen. The
numbers above are of the twelve and stand as they were written. With the
thirteen:

| | Orbits |
|---|---:|
| Strongly connected, with a halting transition | 9,991,252 |
| `dead-halt-20` would take if it were first (exact) | 1,516,380 |
| Left by the five routes of section 3 | 2,553,502 |
| `dead-halt-20` takes of those (exact) | 301,136 |
| … of which `window-cell` and `window-1` took before | 13,017 |
| **Left by the first eleven routes** (exact) | **2,054,433** |
| `window-2` and `window-3` take (from the sample) | about 1,064,000 |
| **`Core`: left by all thirteen** (from the sample) | **about 990,000**, ± 10,000 (two standard errors) |

- **What it takes from the core.** Of the 23,377 machines of the sample that
  the twelve routes leave, `dead-halt-20` accepts 3,532, which is 15.1%:
  about 177,000 of the 1,167,000. Of the sample's 46,945 that ten routes
  leave it accepts 5,772, and of the 41,173 others the two wide windows
  leave 19,845, which is 48.2% of the exact 2,054,433.
- **By depth.** The least `k` at which the test passes, for the 301,136:

  | `k` | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11–13 | 14–16 | 17–20 |
  |---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
  | Machines | 195,560 | 60,292 | 19,540 | 13,026 | 4,697 | 2,428 | 1,851 | 1,256 | 828 | 1,183 | 379 | 96 |

  In the sample of the twelve-route core the same count is 2,470, 640, 222,
  125, 35, 21, 11, 1, 3 for `k` from 2 to 10, then one machine at 11, two at
  14 and one at 19. So depth 13, where the tool's core stops (23.4), has all
  but three of the 3,532, and depth 2 alone has seven in ten.
- **Why depth 20 and one route.** A test at depth `k` passes at every larger
  depth (the last `k` instructions of a longer sequence are a sequence, with
  less known); this is not proved in Lean, and on the sample the letter of
  `dead-halt-20` is `1` exactly where some depth up to 20 passes. The
  compiled test costs 4 µs a machine at depth 13, 10 µs at 16 and 33 µs at
  20, against 3 ms and 20 ms for the two wide windows, so the depth is not a
  cost. Past 20 it becomes one: depths 21 to 28 on the first 27,443 of the
  sample's 45,027 machines that fail at 20 took three minutes and accepted
  none.
- **Why sixth.** The core is the same wherever the route stands. Sixth
  keeps the five letters `Cores.lean` compares with the tool's, and puts a
  test of microseconds before the windows.
- **The same test as the tool's.** On the 114,161 machines of the tool's
  core, `cores dead 4 14` and `multipliers --dead 14` give the same least
  `k` for every machine: 16,858 pass, in the numbers of 23.4. At depth 2 the
  13,212 are also those of `decidability/multipliers/deadhalt.py`.

For `(3, 2)` with the thirteen, exactly: the five leave 3,958, `dead-halt-20`
takes 401, the windows 50, 548, 1,099 and 220, and 1,640 are left where
1,871 were.

**Run for this paragraph:** `cores dead 4 20` on the 9,991,252 in eight
processes (3.5 min), which prints the least depth for each machine;
`cores 4 2 6` on the sample (40 s); `cores 3 2` (50 s). The lists are those
of the run above.

**`Margin` and `Typed` as routes, and the order** (added 2026-12-25, after
the paragraph above). `routes` has fifteen entries: `margin` and `typed`
(`Margin.test 64 32 4096`, `Typed.test 64 32 4096`, the tool's bounds) are
added, and the list is put in the order that costs the kernel least:
`one-sided`, `fenced`, `one-ink`, `pushdown`, `sustained-3`, `dead-halt-20`,
`frontier`, `absorb`, `first-visit`, `margin`, `typed`, `window-cell`,
`window-1`, `window-2`, `window-3`. The decider still depends on `propext`
and `Quot.sound` only. With the fifteen, every figure but the last exact:

| | Orbits |
|---|---:|
| Left by the five routes of section 3 | 2,553,502 |
| `dead-halt-20` takes | 301,136 |
| `frontier`, `absorb`, `first-visit` take | 0 |
| `margin` takes | 1,816,861 |
| `typed` takes | 227,885 |
| **Left by the first eleven routes** (exact) | **207,620** |
| `window-cell`, `window-1` take | 0 |
| `window-2`, `window-3` take (a sample of one in twenty: 0 of 10,381; one machine known) | a few |
| **`Core`: left by all fifteen** | **207,620 less what the two wide windows take: at most 207,619** |

- **Against the tool.** The tool leaves 236,046 after `Margin` and `Typed`.
  On the 2,553,502 the Lean tests alone accept 2,022,971 (`margin`) and
  288,899 more (`typed`), and no machine passes `margin` and fails `typed`.
  On the tool's 2,518,395 they are the tool's cases machine for machine:
  1,999,873, 282,476, and the 236,046 rejected by both. The other 35,107
  are `OneTurn`, which the tool takes on the literature and Lean does not:
  `margin` accepts 23,098 of them, `typed` 6,423, and 5,586 are left. So
  the two leave 241,632 = 236,046 + 5,586, and `dead-halt-20` takes 34,012
  of those.
- **What the 207,620 are**, by the tool's cases: 97,300 of the 114,161 of
  its core (B10), 104,734 of the 121,885 of `Carry` (B9, a hand proof with
  no Lean family), and the 5,586 `OneTurn`. `dead-halt-20` takes 16,861 of
  the tool's core (three more than depth 13 does), 17,151 of `Carry` and
  none of those `OneTurn`.
- **The windows take nothing new.** Every one of the 210,950 machines
  `window-cell` and `window-1` accept passes `margin`. `window-2` and
  `window-3` cost 62 ms a machine on the 207,620, 27 minutes on eight
  processes, so they were run on every twentieth: none of 10,381 passes.
  `0LA0LB_1LC---_1RC0RD_0RC0RA` is among the 207,620 and passes `window-3`
  (above), so the core is at most 207,619; by the sample the wide windows
  take fewer than about 60.
- **The order, and what it rests on.** Kernel time of `decide +kernel` on
  each test, for ten machines of the sample that the five reject: 17 ms,
  4 ms, 0.4 ms, 2 ms and 138 ms for the five; 45 ms for `dead-halt-20`; 1 to
  3 ms for `frontier`, `absorb`, `first-visit`; 31 ms and 104 ms for
  `window-cell` and `window-1`. `margin` is 36 ms where it passes (section
  10) and 0.5 to 2.6 s where it fails; `typed` is about twice `margin` where
  `margin` passes and 1.3 to 3.3 s otherwise, since it runs the search of
  `margin` first; `window-2` is 0.7 s where it passes and 1 to 4 s where it
  fails; `window-3` is 5 s and 6 to 40 s. So `typed` costs the kernel less
  than either wide window and accepts more than half of what reaches it,
  where the windows accept next to nothing: the windows go last. Compiled,
  a machine the five reject costs 33 µs for `dead-halt-20`, 78 µs for
  `margin`, 370 µs for `typed`, 2.6 ms and 14 ms for the wide windows.
- **`margin` could be left out.** It accepts nothing `typed` does not, and
  a machine it rejects pays its search twice. It is kept because its
  decider only runs the machine, and because where it passes it is the
  cheaper test.

For `(3, 2)` with the fifteen, exactly: the five leave 3,958, `dead-halt-20`
takes 401, `margin` 2,763, `typed` 519, the windows none, and **275** are
left where 1,871 were.

**Run for this paragraph:** `cores 4 2 11 9` (the letters of `margin` and
`typed` alone) on the 2,553,502 in eight processes (3 min);
`cores 4 2 15 13` (the wide windows) on every twentieth of the 207,620 in
eight processes (1.5 min); `cores 3 2` (50 s); the kernel times from ten
machines, one file a test. The letters of `dead-halt-20` and of the narrow
windows are those of the runs above. The comparison with the tool uses the
lists of `structure 4 2 --list`.

**Seventeen routes: `one-turn`, `carry` and `sweep` in, `margin` out** (added
2026-12-25, after the paragraph above; it replaces that paragraph's count of
the core). `routes` is now `one-sided`, `fenced`, `one-ink`, `pushdown`,
`sustained-3`, `dead-halt-20`, `frontier`, `absorb`, `first-visit`,
`one-turn`, `typed`, `carry`, `sweep`, `window-cell`, `window-1`,
`window-2`, `window-3`, and the list is for two symbols, since `one-turn`
(`Utmost/OneTurn.lean`, `Utmost/TurnLoop.lean`, section 3.6) is proved for
two only. `carry` is `Carry.testB` of `Utmost/Carry.lean`, with blocks of
one, two or three cells (section 16); `sweep` is `Utmost/Sweeper.lean` with
a sweeper on one side (section 23.3). The decider still depends on `propext`
and `Quot.sound` only. `margin` is left out, as the paragraph above said it
could be: its decider runs the machine for a number of steps exponential in
the longest margin word allowed (32 cells, so more than 2^64 steps on any
input) with no early exit and never returns, where `typed` follows a finite
system; the count below confirms that no machine is lost by it.

| | Orbits |
|---|---:|
| Left by the five routes of section 3 | 2,553,502 |
| Left by the nine read off the table and `typed` (the 207,620 above) | 207,620 |
| `one-turn` takes, of those | 4,631 |
| **Left by the first eleven** (exact) | 202,989 |
| `carry` takes | 104,734 |
| `sweep` takes | 11,434 |
| **Left by the first thirteen** (exact) | **86,821** |
| the four windows, on a tenth of the 91,814 of the first count (9,182) | 0 |
| **`Core`: left by all seventeen** | **at most 86,821** |

- **Counted twice.** The first count, the same day, had `carry` for single
  cells and `one-turn` without the loop on a blank: the first eleven left
  203,390, `carry` took 98,416, `sweep` 13,160, and 91,814 were left. With
  blocks `carry` takes every machine single cells took and 6,318 more (all
  of the tool's `Carry`), and `one-turn` takes 401 more. The stages above
  are those of the first count with the new letters of `one-turn` and
  `carry` joined in; `sweep` was not run again, its letter being known for
  every machine the new `carry` leaves.
- **What the 86,821 are**, by the tool's cases: 86,715 of the 114,161 of its
  core (B10), none of `Carry` (B9), and 106 of the 35,107 `OneTurn` (the
  loop `δ(q, 0) = (1, L, q)` whose turn `δ(q, 1)` writes a blank, section
  3.6). So the Lean core is the tool's core less what `dead-halt-20` and
  `sweep` take of it (16,861 and 10,585), and those 106.
- **Dropping `margin` loses nothing**: the nine and `typed` leave the same
  207,620 as the eleven with `margin` did.
- **The windows.** `0LA0LB_1LC---_1RC0RD_0RC0RA`, the one machine known to
  pass `window-3` and nothing before it in the old order, passes `carry`,
  so no machine is known that a window takes from the core; by the sample
  they take fewer than about 30.
- **Compiled cost** on a machine the earlier routes reject: 2 to 3 ms for
  `carry`, 23 ms for `sweep`.
- **What a decider costs to run.** `typed` answers at once, and so does
  `carry` since its level is compared by its number of digits and never
  formed (600 decisions on tapes of up to 100 cells in about a second, by
  the run of section 16; 2,032 decisions on tapes of up to six cells agree
  with plain runs here). `one-turn` decides by the crossing lemma up to a
  bound on crossings, with a fuel that was not run, and `sweep` runs its
  system for `s · (J + H + s · D + 1)` steps, where `s = n^w · w · m ·` (the
  two table sizes), `w` is the width of the tape and `J`, `H`, `D` come
  from the table: 33,664 steps on the blank tape and 33.6 million on four
  cells for the first sample machine. All pass the audit.

For `(3, 2)` with the seventeen, exactly: the five leave 3,958,
`dead-halt-20` takes 401, `one-turn` 218, `typed` 3,098, `carry` 158,
`sweep` 15, the windows none, and **68** are left where 275 were.

**An eighteenth route, `typed-wide`** (the same day): `Typed.test 256 64
16384`, last in the list, where `typed` is `Typed.test 64 32 4096`. One of
the docket's zigzags (`---0LB_0LC1RC_1LA0RD_1RD1RC`) turned out to be typed
with 77 margin words, past the 64 allowed, which is what suggested it. The
Lean test compiled takes 1,012 of the 86,821 (754 of them already at 128
words, 32 cells and 4,096 steps), so the core is **at most 85,809**; of the
5,950 machines without a certificate from the 5 s search it takes 114. It
costs 20 ms on a machine it rejects, about twenty times `typed`, which is
why it is a second route at the end and not a change to the first. For
`(3, 2)` it takes one more, and **67** are left. Run: `cores 4 2 19 17` with
both bounds as trial routes on the 86,821, two minutes on eight processes;
`cores 3 2` on the 34,904.

**Run for this paragraph:** `cores 4 2 11` on the 271,153 machines of the
tool's three lists (its core, `Carry`, `OneTurn`), which hold the 207,620;
`cores 4 2 12 11` on the 203,390 left, `cores 4 2 13 12` on the 104,974
left, `cores 4 2 17 13` on every tenth of the 91,814; eight processes, ten
minutes in all, six of them `sweep`. Then, with the two families widened,
`cores 4 2 10 9` and `cores 4 2 12 11` on the 203,390 again (two minutes).
`cores 3 2` on the 34,904 (one minute).

## 23. The multiplier regime

Added 2026-12-25, by a separate session working only on the machines whose
visits to the open side go deep (section 17: 42 of a sample of 240), and on
the 34 machines of `4x2-open.md` left in the core. Marks as in the rest of
the note; **[count]** is a count by `examples/multipliers.rs`. Written as
the work went, so later subsections may correct earlier ones.

### 23.0 Plan

1. What a multiplier in four states has to look like: what a round is, where
   its fuel lives, how it stops. Sources: the 28 round maps of `4x2-open.md`
   and traces of deep-visit machines sampled from the core.
2. The second free class without a fence.
3. One integer multiplier and one fuelled rational multiplier taken to the
   kernel with the three-part certificate.

### 23.1 The special machines that a closed set and a rank decide **[L]**

Of the 34 machines of `4x2-open.md` left in the core, three are free loops
and already decided. For the other 31, `utmost rank <machine> --lean mK
--time-limit 240` (default effort, run here, three at a time, under five
minutes in all) finds a closed set and a rank for **22**:

| Kind | Decided | No rank found |
|---|---|---|
| integer multipliers (15) | #12 #16 #17 #20 #21 #30 #31 #35 | #1 #5 #6 #11 #32 #42 #46 |
| rational with fuel (13) | #3 #7 #8 #10 #13 #14 #15 #23 #26 #28 #34 #37 | #36 |
| counters (3) | #47 #49 | #18 |

The 22 are in `lean/Decidability/M4N2/Special.lean`, each block the
emitter's output unchanged: `Decidability.M4N2.Special.mK_decided :
MachineDecidedBy mK (Rank.decide mKClosed mKRank mK)`, on every state and
every finite tape. `lake build Decidability.M4N2.Special` takes 103 s on a
loaded machine; `#print axioms` gives `propext` and `Quot.sound` for all 22.
The module is built by name and is not imported by `Decidability.lean`.

So a fuelled multiplier costs nothing beyond the search when the search
succeeds: no third part and no hand lemma, because fuel is exactly what a
level counts (`4x2-open.md`, section 5). The 12 rational ones show that a
non-regular halting set (`k > v_2(y)`) is no obstacle. What is left of the
34 is nine machines: seven integer multipliers, #36 and #18. Subsection 23.5
takes them up.

### 23.2 What a deep margin holds: one block, so one counter **[N, a sample]**

A sample of 400 machines of the core (seed 1225, `../multipliers/margin.py`). For each side, the least set of margin words of section 10 was grown
to 120 words, and a side called *deep* or *mid* when its words get long and
half, or a sixth, of the visits to words of eight cells or more reach the
far end. 104 of the 400 have such a side (55 deep, 49 mid; 82 of the 104
have a finite set of words on the other side). The 28 multipliers and the
three free loops of `4x2-open.md` all come out deep or mid, and the three
counters #18, #47, #49 do not.

**In all 104 the long margin words are a single periodic block:** `x u^n y`
with `u` one of `1`, `01`, `10` (a few of period 3), and `x`, `y` of at most
four cells, `x` nearest the input. So a deep margin is a unary counter, and
the question about a machine is what a visit does to `n`.

**The visit map.** For an entering state `q` and a type `(x, u, y)`, a visit
to `x u^n y` ends in a halt, never comes back, or comes back in a state `q'`
leaving `x' u'^n' y'`. Tabulating this for `n ≤ 36` and fitting each residue
class of `n` (`../multipliers/vmap.py`) gives, for every one of the 104
but two, rules of the form

> `(q, x u^n y)`, `n ≡ r (mod M)` → halt, or never, or `(q', x' u'^(an+b) y')`

with `M ≤ 12`. For #26 the left margin reads `B: 1^n → B: 1^(3n/2+2)` for
`n` even and a halt for `n` odd, and for #32 the right margin reads
`C: 1^n → D: 1^(2n+2)`, `A: 1^(2n+1)`, `B: 1^(2n)` for `n ≡ 0, 1, 2 (mod 3)`:
a round of `4x2-open.md` is **one visit**, and the multiplication happens
inside it.

**Slopes in the sample.** Counting cells, so that `1^n → (01)^(n/2)` has
slope 1:

| Slopes of the visit map on the deep side | of 104 |
|---|---:|
| all 1: every visit changes the length of the block by a bounded amount | 100 |
| 1 and 2 | 1 |
| 1 and 3/2 | 1 |
| no fit at these bounds | 2 |

So the deep-visit machines of the core are, almost all of them, **sweepers
and not multipliers**: the head crosses the block a bounded number of times
a visit, tests its length modulo a small number, and adds or removes a few
cells. A true multiplier is about one machine in a hundred of the core by
this sample, of the order of a thousand machines and not twenty thousand.
The two regimes need different arguments, and the first is easy (23.3).

### 23.3 `Sweep`: a margin that is a counter with bounded steps **[H]**

The sweepers of 23.2 are a family, by a table the tool builds and an
argument that a machine with such a table is decided. Setting and words as
in section 10: a *visit* to a margin runs from the head's step onto its
first cell to its step back onto the input; it is a function of the
entering state and the margin word.

**Cuts.** A *cut* is the boundary between two neighbouring cells of the
margin, not the one next to the input. The *crossing sequence* of a visit at
a cut is the list of its moves across the cut, each with its direction and
the state after it.

*Lemma P (repeating a stretch).* Let a visit from state `q` to the word
`a s b` have the same crossing sequence at the cut before `s` and at the cut
after `s`, with `a` not empty. If the visit comes back in state `q'` leaving
`a' s' b'` (`a'`, `s'` what the cells of `a`, `s` hold at the end), then for
every `j ≥ 1` the visit from `q` to `a s^j b` comes back in `q'` leaving
`a' s'^j b'`. If it halts, so does the visit to `a s^j b`. If it never comes
back, and from some moment on the head stays on cells that are all beyond
`s` or all before `s`, the visit to `a s^j b` never comes back.

*Proof.* This is the cut-and-paste lemma for crossing sequences of a
one-tape machine **[Lit: Hennie 1965; Hopcroft and Ullman 1979, section
12.2; recalled, not looked up]**. In outline: what the head does inside a
stretch of cells between entering it and leaving it depends on what the
stretch holds and on the side and state of entry. Number the crossings of a
cut in time. By induction on time, in the run on `a s^j b` the `i`-th
crossing of every one of the `j + 1` cuts around the copies of `s` is the
`i`-th entry of the common sequence, each copy of `s` is entered and left
exactly as `s` was, and so ends holding `s'`; `a` and `b` see what they saw.
A run that never comes back is cut at the moment named: up to it the lemma
for finite runs applies, and after it the head stays in a part of the tape
that is as it was. ∎

**The table.** Fix `MC = 12` cells. A *block* is the set of words `x u^n y`
with `x`, `y` of at most four cells, `u` one of ten units of at most three
cells, `n·|u| ≥ 36` and `n·|u| ≡ r (mod MC)`. The table of a side is a
finite set `K` of words and blocks with:

1. the empty word is in `K`;
2. for every word of `K` and every state that can enter the margin, the
   visit halts, never comes back (the criterion of section 10, or a
   configuration that repeats), or comes back leaving a word that is in `K`
   or in a block of `K`;
3. for every block of `K` and every such state, one run: the visit to the
   shortest word of the block's class with at least 24 cells of `u`, with
   two cuts inside the `u`-part, `MC` cells apart, that satisfy Lemma P;
   if it comes back, the word it leaves is `x' u'^n' y'` with both cuts
   inside the `u'`-part;
4. the block that 3 leads to, for words of at least 36 cells, is in `K`,
   and where the answer to a word of the block is shorter than 36 cells it
   is in `K` as a word.

*Lemma S1.* With such a table, whenever the head is not in the margin the
margin holds a word of `K` or of a block of `K`; and a visit to a word
`x u^n y` of a block ends as the block's run does, in the same state, with
`n'·|u'| − n·|u|` the same number `Δ` of cells for the whole block.

*Proof.* The stretch between the two cuts is `MC` cells of a `|u|`-periodic
word and `|u|` divides `MC`, so repeating it `j` times gives the word of the
same block with `(j − 1)·MC` more cells; the same for the answer. Lemma P.
The first claim is the induction of section 10. ∎

*Lemma S2 (decision).* A machine with a finite set of margin words on one
side (section 10) and a table as above on the other is decided.

*Proof.* Fix an input. Let `F` be everything but the open margin: state,
head, input cells, the word on the finite side. `F` has finitely many
configurations. The run is a sequence of *moments* at which the head enters
the open margin, each given by a configuration `f` of `F` and the margin
word, which is a word of `K` or a block with a length `L`. From one moment
the next is computed by the table and a bounded simulation, unless the run
halts or a visit never comes back. Simulate, and stop when

- (a) the run halts;
- (b) a visit never comes back, or a moment repeats: no halt;
- (c) two moments `t₁ < t₂` have the same `f`, the same block and lengths
  `L₁ ≤ L₂`, and every moment between them has a block of at least
  `36 + D` cells, `D` the largest `−Δ` of the table: no halt, because the
  stretch from `t₁` to `t₂` used only the block rules, which do not look
  at the length, so it repeats from `t₂` with lengths at least as large.

One of these happens. If not, the run is infinite and no moment repeats.
There are finitely many moments with a word of `K` or a length below any
given bound, so the lengths tend to infinity. From some moment on all are
at least `36 + D`, and then `(f, block)` at one moment fixes it at the next,
so it comes round with a period; over a period the length changes by a
fixed `δ`, and `δ ≤ 0` contradicts either "no moment repeats" or "tends to
infinity". So (c) happens. ∎

**Counts** (`cargo run --release --example multipliers -- CORE`, 8 s for the
114,161): each side of each machine is `Blank` or `Fin` (finitely many
words, at bounds of 400 words and 72 cells), `Sweep` (a table), or the
reason no table was built.

| Sides | Machines | |
|---|---:|---|
| `Blank` or `Fin`, and `Sweep` | **12,670** | decided by Lemma S2 |
| `Blank` or `Fin` on both | 1,120 | `Margin` at larger bounds: `structure --list` with `MARGIN_WORDS=400 MARGIN_CELLS=72 MARGIN_STEPS=60000` says `Margin` for all 1,120 |
| `Sweep` on both | 1,077 | two counters; not argued |
| a side with no pair of cuts (`NoCut`) | 3,149 | the multipliers, 23.4 |
| a side of another shape (`BadShape`), none `NoCut` | 4,982 | two blocks, longer affixes or units; not looked at |
| a visit not resolved in 60,000 steps (`Unknown`), neither of the above | 6,154 | mostly a visit that never comes back and is not a plain runaway |
| too many words on a side, the other `Blank`, `Fin`, `Sweep` or the same | 85,009 | the counters |

So **the core falls to 100,371** if `Sweep` and the wider `Margin` are
taken (114,161 − 12,670 − 1,120). The counts are the tool's. As a test of
the tool and of Lemma P together, with `CHECK=1` every block rule of every
accepted table is replayed on the words 12, 24 and 60 cells longer: no
mismatch in any of them **[N]**. Lemma S2's procedure is not implemented.

What `Sweep` is not: `Typed` (section 11) does not take these machines even
at the larger bounds, although a residue is a type; I did not find out why.

**In Lean [L]** (2026-12-25). `lean/Utmost/Sweeper.lean`, for any number of
states and symbols:

    Sweeper.decided_of_cert :
      certB D K M c = true → MachineDecidedBy M (decideC K c M)
    Sweeper.machineDecidedBy (ps : List Nat) (D K : Nat) (M : TM m n) :
      test ps D K M = true → MachineDecidedBy M (decide ps D K M)
    Sweeper.family : Family m n     -- test [1, 2, 3, 4, 6, 12] 72 60000

A certificate `c` says which side sweeps and holds a certificate of `Typed`
(section 11: a table of `Margin` or a typing) for the other side and a table
for the sweeping one. `test` takes it from a search, a port of
`multipliers.rs` that is not proved; what is proved is that a certificate
that passes `certB` decides the machine. Axioms: `test`, `decide` and `certB`
`propext`; the theorems `propext`, `Classical.choice`, `Quot.sound`. Lemma P
is proved and not cited: `lean/Utmost/Paste.lean`, on the tape as a function
of the cell, carried here to a visit on a zipper (`pump_halt`, `pump_back`,
`pump_beyond`, `pump_before`). **The family takes all 12,670**, with no
restriction on the blocks: its test is true of every one of them, evaluated
by `lean --run` and not in the kernel, which has checked twenty. Lemmas P
and S1 hold as the Lean statements below; Lemma S2 holds with another proof.
What differs, and what the text above needed:

- *A block is three words, and a rule is two equalities of words.* An entry
  of the table is `(pre, rep, post)`; its word with the counter `L` is
  `pre repᴸ post`, for `L ≥ 1` (`rep` empty: one word, `L = 0`). The rule of
  a block for a state is one run, on the word with the counter `0`, written
  `a s b` with `|s| = |rep|` and `a` not empty, and checked to satisfy
  `a s s b = pre rep post`. A run that comes back leaving `a' s' b'` names an
  entry and a counter `c ≥ 1`, and the check is that `a' s'ᵗ⁺¹ b'` and
  `a' s'ᵗ⁺² b'` are that entry's words with the counters `c` and `c + 1`
  (`t` below). Two instances give all of them (`pump_words`: if
  `a s b = u rᶜ v` and `a s s b = u rᶜ⁺¹ v` then `a sʲ⁺¹ b = u rᶜ⁺ʲ v`), with
  no assumption on how `s` lies in the block. So the units, the residues
  modulo 12, "both cuts inside the `u'`-part" and "`|u|` divides `MC`" are
  not in the statement, and the step "the same for the answer" of Lemma S1 is
  a check. The tool's block `(x, u, y, r)` is the entry with
  `pre = x u^((24 + r)/|u|)`, `rep = u^(12/|u|)`, `post = y`.
- *The counters a rule is used for.* By item 4 the answer to a short word of
  a block may be a word of `K` and not of a block, and Lemma S1 does not say
  from which length the rule holds. A row of the Lean table has a list
  `small`: the visits to the words with the counters `1, …, t`,
  `t = |small|`, are followed directly, each with its own check as for a
  word, and the rule answers the counters above `t`, where its answer has
  the counter `c + (L − t − 1) ≥ 1`.
- *"From some moment on the head stays beyond `s`, or before `s`"* (Lemma P,
  third case) is a hypothesis about an endless run, and a check needs
  something finite that implies it. There are two certificates. `beyond a b
  k`: after `a` steps a stretch of `b` steps comes round in the sense of
  `Margin.loopB`, keeping `k` cells behind the head; the cell from which the
  run then holds the repeating zipper is beyond `s`; and the two cuts have
  equal crossing sequences after `a + b` steps. `before a b`: after `a`
  steps the head is before `s`, `b ≥ 1` steps later the state and the whole
  zipper are as they were, the cut before `s` is not crossed in between, and
  the two cuts have equal crossing sequences after `a` steps. The tool's
  test for "never" yields one of the two for every rule of the 12,670 that
  needs one.
- *Lemma S2 by a bound, not by the stopping rule.* The procedure (a)–(c) is
  not what Lean has. Its proof that one of them happens is a limit argument
  and gives no bound, and (b) leaves out a run that from some moment never
  enters the open margin again, which has no next moment. In Lean the machine
  is a system (`sstep`): a control (state, the input cells, the type of the
  finite side, the entry of the open side) and the counter; a step of the
  system is a step of the machine on the input or a whole visit to a
  margin, and a visit that never ends is a step to the same configuration.
  With the *threshold* `H` one more than the longest `small`, the system
  does not look at a counter `L ≥ H` (its step commutes with adding to it),
  a step raises the counter by at most the *rise* `D` of the table, and a
  step from below `H` leaves it at most the *jump* `J`, found by running the
  answers below `H`. For such a system `Utmost/Threshold.lean` proves: it
  halts exactly when it halts within `N · (J + H + N · D + 1)` steps, `N`
  the number of control states, here `nʰ · h · m ·` (types of the finite
  side) `·` (entries), `h` the cells of the input. The decider runs the
  system that long. The argument is (c) and one step more (`stretch_le`):
  in a run that halts, along a stretch of moments at or above `H` the
  counter never exceeds its value at the start of the stretch by more than
  `N · D`, because among the first `N + 1` of them two have the same
  control, by (c) the counter is smaller at the second, and from then on the
  stretch goes on with that period, lower each time round.
- *The finite side* is any certificate of `Typed`, not only a list of words;
  the search produces lists of words.
- *The period.* Nothing in the check knows the number 12. The search takes
  the period as an argument (a block is `x uᵏ y` with `k·|u| ≥ 3p` and
  `k·|u| ≡ r` modulo `p`, the rule's run on the word with `2p + r` cells),
  and the family tries `p = 1, 2, 3, 4, 6, 12` in turn and keeps the first
  certificate that passes. With `p = 12` it is the tool's search. A shorter
  period gives a smaller table and a cheaper check: of the 12,670 the
  family settles 109 with `p = 1`, 7,169 with `p = 2`, 2,389 with `p = 3`,
  2,011 with `p = 4`, 887 with `p = 6` and 105 with `p = 12`.
- *More than two symbols.* The check and the theorem are for any `n`; the
  search knows only the tool's ten units, which are words over `0` and `1`.

**Compared with the tool** (`decidability/open4x2/SweeperFlags.lean`, which
prints for each side whether the search with `p = 12` closes, with or
without a block, and whether its table passes the check; against
`multipliers --out`): no difference on either side of any machine, on every
orbit of `(3, 2)` (153,929), on 20,000 tables of `(4, 2)` drawn uniformly at
random, on every tenth machine of the core (11,416) and on the 12,670; and
every table the search found passed its check. The family, with its shorter
periods, takes every machine with one side finite and the other `Sweep` in
these files and a few more: 7,558 orbits of `(3, 2)` against 7,556, 1,503 of
the 20,000 random tables against 1,489, and 1,299 of the tenth of the core
against 1,277. Of those 22 in the core, 5 have both sides finite for the
tool and 17 have a side that the tool's search does not close with 12
cells, so the whole core should hold on the order of 170 machines beyond
the 12,670; I did not run it (the harness prints the period as a third
field). **In the kernel** the test on 16 machines drawn
at random from the 12,670 takes 0.6 to 7.1 s a machine, mean 2.6 s
(`decide +kernel`, whole file, eight at once), so the 12,670 would cost about
nine hours of one core; with `p = 12` alone the same 16 take 10 to 85 s,
mean 40 s. Four machines are in `lean/Decidability/SweeperSamples.lean`: one
whose rules halt or come back, one with `beyond`, one with `before`, one with
a counter followed directly. Not in Lean: `Sweep` on both sides (1,077), and
no route to the class theorem yet.

### 23.4 `DeadHalt`: a halt that nothing can reach after a few steps **[H]**

Found by reading the most Collatz-like machine the multiplier probe of 23.5
turned up, `---0LB_1RB1RC_1LA1RD_0LB0LD`. Its left margin multiplies by 5/3
in all three residue classes and its runs from a blank tape go round nine
times and more. It halts within two steps or never: `A0` is the only halt,
`A` is entered only by `C0 → 1LA`, `C` only by `B1 → 1RC`, so `A` always
arrives on the cell `B` has just written a one on. Its dynamics are hard and
its halting problem is trivial. The same holds for a large part of the
core, and it is a property of the table.

**Definition.** A *`k`-run* is a sequence of `k` instructions, each starting
in the state the one before ends in, followed on cells of which only those
written inside the sequence are known: an instruction on a cell written
earlier in the sequence must read what was last written there, and on any
other cell it may read anything. The machine is `DeadHalt(k)` if no `k`-run
ends in a state `h` on a cell that is known to hold `s`, or is not known,
with `(h, s)` a halting pair.

*Lemma D.* A `DeadHalt(k)` machine halts within `k` steps or never, from
every state and every tape. So "run `k` steps" decides it.

*Proof.* If a run executes `k` instructions or more and then halts, its last
`k` instructions are a `k`-run (the tape is what they wrote, where they
wrote), and it ends in the halting state on the halting symbol. ∎

**Counts** (`multipliers CORE --dead 14`, under a second):

| Least `k` | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11–13 | all |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Machines of the core | 13,212 | 2,333 | 683 | 404 | 150 | 24 | 24 | 14 | 11 | 3 | **16,858** |

**Check [N].** Every start of span 8 (all states and head positions, 400
steps) on 661 of the machines with `k = 2` and on 501 with `k = 3` to `8`:
the latest halt is at step `k` exactly, in every group.

**With 23.3.** 2,270 of the `Sweep` machines and 45 of the wider `Margin`
ones are also `DeadHalt`. Together the three take 28,333 machines, and
**the core falls from 114,161 to 85,828**. By the kinds of 23.3, what is
left: 75,059 counters, 3,776 with an unresolved visit, 4,197 of another
shape, 673 with two `Sweep` sides, and **2,123 with a `NoCut` side, the
multipliers**. None of the 34 special machines is `DeadHalt`.

**In Lean [L]** (2026-12-25). `lean/Utmost/DeadHalt.lean`, for any number of
states and symbols:

    DeadHalt.machineDecidedBy (k : Nat) (M : TM m n) :
      deadB k M = true → MachineDecidedBy M (decide k M)

with `decide k M q t` the answer to "has the run from `q` on `t` halted
after `k` steps". The test and the decider depend on no axiom, the theorem
on `propext` and `Quot.sound`. Lemma D holds as stated; what the Lean proof
adds is the definition, which the hand proof leaves to the phrase "the tape
is what they wrote, where they wrote".

- *What is known* is a zipper around the head: the cell under it and the
  cells to its left and right, nearest first, each `some s` (the sequence
  last wrote `s` there) or `none`, with `none` beyond both lists. A sequence
  starts in any state with nothing known. An instruction of state `q` on
  symbol `s` can be next if its entry does not halt and the head cell is
  `none` or `some s`; it makes the cell `some w` and moves the zipper. After
  `k` instructions the sequence *ends on a halt* if the entry of its state
  halts on some symbol the head cell allows. `reach M k q L h R` is the
  search for such a sequence and `deadB k M` says no state has one.
- *The lemma that carries it* (`reach_of_run`): if a zipper agrees with a
  tape (every `some s` is on the tape), and the machine run on that tape for
  exactly `k` steps is then on a halting entry, then `reach` holds for the
  zipper. The empty zipper agrees with every tape. So with the test passed
  no run, from any state and tape, is on a halting entry after exactly `k`
  steps; a run that is there after `j ≥ k` steps is, taken from step
  `j − k`, one that is there after exactly `k` (`no_late_halt`).
- *The same test as the tool's.* The cells a sequence has written are the
  cells it has been on, an interval, so the zipper holds what the tool's
  list of positions holds, and the two searches take the same branches. On
  the 114,161 machines the two give the same least `k` for every machine.
- *What the test means.* A sequence found by `reach` can be run on a tape:
  write on each cell it reads as unknown the symbol it reads there. So
  `deadB k M` fails exactly when some state and tape halt at step `k + 1`
  and no sooner. This converse is not in Lean. It says the test loses
  nothing at its depth: a machine that fails it at every depth has halting
  runs of every length.

It is a route of the core theorem at depth 20; the counts against the Lean
core are in section 22.

Why earlier families missed these: every family of sections 3 to 16 is
about what the tape can hold. None asks whether the halt can be reached. The
surveys saw nothing because these machines are easy for a certificate (a
closed set over windows); the tree had no family for them.

### 23.5 The multipliers, and the second free class

**The list.** 3,149 machines of the core have a side with no pair of cuts
(`NoCut`, 23.3). All 28 multipliers and the three free loops of
`4x2-open.md` are among them, and the fourth free loop. Fitting the visit
map of that side as in 23.2 (`../multipliers/vcat.py`; `n ≤ 36`, a
minute for the list) **[N]**:

| Visit map of the `NoCut` side | Machines | not `DeadHalt` |
|---|---:|---:|
| slope 1 only: a visit that takes about `n²` steps and changes the block by a bounded amount (a shift, as the `1 0^a` phase of #26) | 1,357 | 845 |
| integer slopes (2, 3, 4) | 1,274 | 819 |
| a slope that is not an integer (3/2, 4/3, 5/3, 5/2, …) | 480 | 423 |
| no fit | 38 | 36 |

In the 480, a rule often has **two or three residue classes that all come
back multiplied**: 254 machines have such a rule. For instance
`---0LB_0LC1LB_1RC1RD_1LD0RA`, state `B` on `1^n` in the left margin:
`n ≡ 0, 1, 2 (mod 3)` give back `1^(4n/3+2)` in `C`, `1^((4n+5)/3)` in `D`,
`0 1^((4n+1)/3)` in `A`. So a division with several live remainders is
common in four states. What decides whether it is a problem is what the
rest of the machine does with the answer.

**The probe [N].** For each of the 518 machines with a slope that is not
an integer or with no fit, every entering state and every block `1^n`,
`6 ≤ n ≤ 29`, on an otherwise blank tape, 2·10⁶ steps (`../multipliers/orbit.c`; 13 s): the length of the margin at each entry, and the number of
entries at which it has grown by a quarter or more.

- 498 machines: at most one multiplication in any run. The division is
  there, and nothing brings the head back for a second one without input.
- 21 machines show two or more in a row. Eleven are `DeadHalt`. One is a
  two-sided bouncer whose short blocks grow by a quarter (not a
  multiplier loop). **Nine have a loop that restarts from the tape alone:**

| Machine | Loop on a blank tape | Ends |
|---|---|---|
| #2, #4, the fourth of section 6 | `y ↦ 3y/2` | halt, by a valuation (kernel) |
| #27 | `u ↦ 5u/3` | halt or the closed set (kernel) |
| `---1LB_0RC0RB_0LD1RC_1LD1LA` | #27 with `C0 → 0LD`: `C: 1^n → B: 1^((4n−2)/3)` for `n ≡ 2 (mod 3)`, and `B` restarts at the fence; `n ≡ 1` gives `A` (halt), `n ≡ 0` gives `D` (runs left for ever) | halt or runaway; one free class |
| `---0LB_0RC1LA_1RD1RC_1LB1LD` | `B: 1^n → C: 1^(3n/2)`, `n` even (odd halts); `A: 1^n → D: 1^((3n−1)/2)`, `n` odd (even halts); between rounds the other margin adds `k` cells in round `k`. From `A: 1^19`: 28, 42, 63+1, 96+2, 147+3, 225+4, halt at step 34,319 | halt; one free class a rule. With `y = x + 2k + 4` the round is `y ↦ 3y/2` |
| `---1LB_0RC0LA_1RD1RC_1LB1LD` | the same with `A` and `B` exchanged | halt; one free class a rule |
| `---0LB_1LB1LC_0RD0RC_1LA1RD` | `D: 1^n 01 → 1^(3n/2−2) 011` and back, both parities come back, in `C` or `B` | no halt in the loop: the class that does not go round runs away |
| `0LB0LA_0LC1LB_1RD---_1RD1RA` | `B: 1^n → A: 1^((5n+1)/2)`, `n` odd | no halt in the loop: `n` even runs away |

So **three free loops that halt are new**, none of them in the list of 153:
the survey could not see them (section 6 said why). Each has one free class
a rule and ends by a valuation, so each needs an exempt set and an
induction of the kind in `M4N2FreeMore.lean`. They are siblings of #27, #42
and #46 by one instruction. **Seven halting free loops are now known, four
of them decided.**

**A machine with three live classes, and why it does not matter.**
`---0LB_1RB1RC_1LA1RD_0LB0LD`, with `A` entering the left margin on `1^n`:

> `n ≡ 0 (mod 3)`: back in `D` with `1^(5n/3 − 1)`;
> `n ≡ 1`: back in `B` with `1^((5n + 1)/3)`;
> `n ≡ 2`: back in `C` with `1^((5n − 1)/3)`.

By hand **[H]**: `A`, `B`, `C` carry a hole left through the block, four
steps a cell, leaving it as it was; at the left end `B` turns on the blank
beyond it and fills right to the first one it meets, `C` passes the next,
`D` erases the third and everything back to the left end, and `B` starts
again two cells further left. A trip moves the edge of the erased part
three cells right and the left end two cells left, so `n` cells become
`5n/3`, and the remainder is the state in which the edge meets the input:
`B`, `C` or `D`. All three go on: `C` on a blank writes a one and re-enters
as `A` at once; `D` re-enters as `B`, which comes back as `C`; `B` fills
right to the next one of the other margin and comes back as `D`. From
`A: 1^18` on a blank tape the block is 29, 48, 79+2, 134+2, 227+2, 382+2,
639+4, 1072+4, 1793+4, … with residues 2, 0, 0, 1, 1, 0, 1, 2, and the run
is still going at 3·10⁶ steps **[N]**; other starts end with `B` running
right for ever. Whether every orbit ends that way is a question of Mahler's
kind and I see no way to answer it.

This is the Collatz-like dynamics that `4x2-open.md`, section 7, asked
about: **four states do leave room for an exchange with three live
remainders and a restart from the tape alone.** The conjecture there, as
stated, is false. But the machine is `DeadHalt(2)` (23.4): it halts within
two steps or never, so its halting problem is trivial and it explains
nothing about the cell. Building the exchange and its restarts uses seven
instructions, and the eighth, the halt, is in a place nothing reaches.

**What is proved and what is not.**

- *Proved [H]:* a `DeadHalt` machine is decided whatever its dynamics
  (Lemma D); a machine with a finite side and a `Sweep` side has no free
  loop at all, with one class or two (Lemma S1: every visit changes the
  block by a bounded amount, so no round multiplies).
- *Proved [H]:* in a multiplying visit some cut of the block is crossed an
  unbounded number of times as `n` grows. If the crossing sequences at the
  cuts of the block were bounded, two cuts a multiple of the rule's modulus
  apart would have the same one for `n` large, and by Lemma P the answer
  would grow by exactly the stretch repeated, which is slope 1. This is
  section 13, item 3, in a sharper form: the trips of a round all pass one
  place.
- *Not proved:* that an exchange must be a marker and a growing end. It is
  not true of a head in a periodic block in general: on a block of blanks
  a machine can run a counter. For these machines it would have to come
  from a table of the trips, one per machine.
- *Checked, not proved [N]:* among the 518 machines of the core whose
  multiplying side the table recognises, no machine has a loop on a blank
  tape in which two residue classes go round and a third halts. The loops
  with two or three live classes are in machines whose halt is dead or
  whose other classes run away.
- *Not covered:* the 4,197 machines with a side of another shape and the
  3,776 with an unresolved visit (23.4), where a multiplying side may hide
  behind an affix of more than four cells or two blocks; and loops that
  need a context that is not blank, as #27's does.

So the question is now narrower. A Collatz-like halting problem in `(4, 2)`
needs a rule with two classes that come back multiplied, a third outcome
that halts, and a halt that stays reachable; the first is common, and the
three together were not seen. The finite check that would settle it for
the recognised multipliers is the table of *moments* of Lemma S2 with the
rules of 23.2 in place of the block rules: 423 machines.

### 23.6 The shapes, with what decides each

For a machine with a finite set of words on one side, write the run as the
*moments* of Lemma S2: a configuration `f` of the finite part and the open
margin, which is a short word or a block `x u^n y`. If every visit to a
block is given by a rule

> `(q, x u^n y)`, `n ≡ r (mod M)`, `n ≥ n₀` → halt, never, or
> `(q', x' u'^((a n + b)/p) y')`

then the machine is a finite control with one counter, and its shape is the
set of slopes `a/p`. A round of a multiplier is one visit; its fuel is
whatever `f` has to hold for the control to ask for that visit again.

| Shape | Slopes | Decided by | Machines of the core |
|---|---|---|---:|
| **S, sweeper** | 1, rules proved by two cuts | Lemma S2 **[H]** | 12,670 **[count]** |
| **S′, shifter** | 1, but a visit takes about `n²` steps and no two cuts agree | Lemma S2, once its rules are proved | 845 not `DeadHalt` **[N, fitted]** |
| **I, integer multiplier** | integers `≥ 1` | Lemma I below, once its rules are proved | 819 **[N, fitted]** |
| **R, rational multiplier** | some `a/p` not an integer | fuel (a rank), or a valuation (an exempt set and an induction), machine by machine | 423 **[N, fitted]**; 36 more with no fit |

*Lemma I (integer slopes) [H, given the rules].* If every rule has `p = 1`
and `a ≥ 1`, the machine is decided, by the procedure of Lemma S2 with (c)
read as: two moments with the same `f`, the same block and residue,
`L₁ ≤ L₂`, and all lengths between them above the thresholds. *Proof.* The
image of a residue class mod `M` under `n ↦ a n + b` is in one class, so
`(f, block, residue)` at one moment fixes it at the next while the lengths
are above the thresholds; and each rule is increasing in `n`, so the
stretch from `t₁` to `t₂` repeats from `t₂` with lengths at least as large.
If the run is infinite and no moment repeats, lengths tend to infinity, the
sequence of `(f, block, residue)` is periodic, and over a period the length
goes through an increasing affine map that does not send it down. ∎

That is the reason integer multipliers are easy (`4x2-open.md`, section 3),
as a statement about the whole shape and not about one family of inputs.
It fails for `p > 1` at one point only: the residue of `(a n + b)/p` mod `M`
is not fixed by the residue of `n`. A valuation is exactly the information
that is lost.

*What a rational multiplier needs.* Let a *multiplying moment* be one whose
visit uses a rule with `p > 1`.

- **Fuel.** If there is a rank on `f` that no moment raises and every
  multiplying moment lowers, a run has at most as many multiplying moments
  as the rank of its input, and between them it is a shape-I machine. The
  12 rational machines of 23.1 are of this kind, and the rank the search
  finds for each is that statement in the kernel.
- **One free class.** If a multiplying moment can come round with `f`
  unchanged, the run from it is the orbit of a map `n ↦ (a n + b)/p` on one
  residue class, which leaves the class after `v_p` of an affine function
  of `n` rounds. Seven machines (23.5). The other margin may add a term
  that grows with the round, as in `---0LB_0RC1LA_1RD1RC_1LB1LD`, where
  the invariant is `y = x + 2k + 4` in the block `x` and the round `k`.
- **Two free classes with a live halt:** not seen (23.5).

What a rule costs to prove. For shape S the two cuts are the proof. For the
other shapes a rule is an induction over the trips of the visit: a marker
that moves `q` cells a trip while the stretch it has to cross shrinks by
`p` (section 13, item 4), which is what `Free4.round` is in the kernel. I
did not build a checker for such rules, so the last three rows are fitted
tables, not families.

### 23.7 The 34 special machines

| | Machines | Where |
|---|---|---|
| free loops, decided before | #2 #4 #27 | `M4N2Free.lean` |
| closed set and rank, default search | #3 #7 #8 #10 #12 #13 #14 #15 #16 #17 #20 #21 #23 #26 #28 #30 #31 #34 #35 #37 #47 #49 | `M4N2/Special.lean` |
| closed set and rank over labelled side automata | #1 (`w2` both sides), #6 (`w2` left), #42 (`pe` left), #46 (`w1` left) | `M4N2/SpecialLabelled.lean` |
| not decided here; decided since by a rank with exempt configurations and an induction (section 24) | #5 #11 #32 #36 #18 | `M4N2/Hard/` |

**29 of the 34 are decided in the kernel** by this section, and the other five by section 24; 26 of them new here, all with
axioms `propext` and `Quot.sound`. For #42 and #46 the closed set is empty:
every run of those two machines halts.

`cargo run --release --example docket -- <machine> --menu` tries a fixed
list of labelling automata on either side; a label leaves the closed set
alone and gives the rank classes to tell apart (the tool and the idea are
the `(2, 3)` docket's). It finds a rank for four of the nine machines the
default search left, in 40 s to 9 minutes each.

The five that are left, and what was tried on each (all run here):

- **#11** and **#32**: the menu, the greedy combination of menu labels
  (stopped at 500 s), and on either side a count of cells modulo 3 and 6
  from the farthest one, a count of ones modulo 3, and the length modulo 3
  of the run of blanks next to the head: no rank; 13 to 76 transitions
  left. For #32 also the exempt sets `B:.*[1]111`, `B:.*[1]1111` and
  `B:.*[1]1*` (#27's, of which #32 is the integer sibling): 9 or 10
  transitions left. #32 has a free round (`m ↦ 2m + 3`), which a rank has
  to pass through once.
- **#36**: the menu, no rank (24 left at best).
- **#5** and **#18**: closed sets of 127 × 15 and 27 × 4 side states; the
  menu did not finish in 9 minutes.

By 23.6, #11 and #32 are shape I with the other side blank (#11:
`B: 1^n → C: 1^(3n+1)`; #32: `C: 1^n → 1^(2n+2), 1^(2n+1), 1^(2n)` by
`n mod 3`), so Lemma I decides them once their rules are proved; that is a
different certificate from a rank, and the one I would build next for
these. #5 has integer rules too, but its other side has too many words for
the lemma as stated, and #36 is shape R with fuel (`B: 1^n → B:
1^((3n+7)/2)`, `n` odd).

### 23.8 What was run

All by this session, 2026-12-25, nothing longer than nine minutes and
nothing over the class but the three counts below.

- Over the 114,161 machines of the core (the list from `structure 4 2
  --core`, 46 s): `multipliers CORE` (the tables of 23.3, 8 s; with
  `CHECK=1`, the replay of every rule), `multipliers CORE --dead 14`
  (under a second), and `structure --list` with raised bounds on the 1,120
  machines of 23.3.
- On lists cut out by those counts: the fitted visit maps of the 3,149
  machines with a `NoCut` side (a minute), the blank-tape probe of 518 of
  them (13 s), every start of span 8 on 1,162 `DeadHalt` machines (5 s).
- On samples and single machines: the margin words and visit maps of 400
  machines of the core and of the 34; traces.
- `utmost rank` on 31 machines, `docket --menu` on nine, `docket --greedy`
  and four hand-made labels on #11 and #32, three exempt sets on #32.
- `lake build Decidability.M4N2.Special Decidability.M4N2.SpecialLabelled`
  (103 s and 5 s), `#print axioms` on the 26 theorems; `cargo test
  --release` (88 pass; nothing under `src/` changed).

Kept: `examples/multipliers.rs`, the two Lean modules, the probes in
[`../multipliers/`](../multipliers/) with the commands, and the fitted visit
maps and blank-tape orbits in `../data/4x2-nocut-visitmaps.tsv` and
`../data/4x2-rational-orbits.tsv`. Nothing
was looked up outside the repository; the two citations in Lemma P are
from memory.

## 24. The hardest machines, one by one

The five special machines 23.7 left, and the three halting free loops of
23.5, each by the three-part certificate of `lean/Utmost/Exempt.lean`: a
closed set, an exempt set whose configurations are settled by an argument
about the machine, and a rank outside both. One module a machine under
`lean/Decidability/M4N2/Hard/`. Marks as in the rest of this file; **[L]**
here means the module builds and `#print axioms` on its `decided` and its
`decider` shows `propext` and `Quot.sound`.

What made the difference from 23.7: there the exempt sets tried were the
starts of rounds, a thin set, and the rank was left to explain the rest of
the multiplication. Here the exempt set is **every configuration in which
the multiplying side is in its simple form** (a block of ones and then
blanks, say), whatever the state, the head cell and the other half-tape.
The search then has nothing to do with the multiplication at all: what is
left for the rank is how a tape that is not of that form comes to be, and
that is a count that falls. The argument about the machine is longer than a
block rule, since it has to follow the machine through the whole of the
other half-tape, but it is an induction on that half-tape with the block
rule inside it.

### 24.1 #11 `0LB0LA_1RC1LB_1RD0LA_1RB---` **[L]**

`B`, `C`, `D` in turn fill blanks with ones, moving right (a *fill*). At the
first one the fill meets:

- `D` halts;
- `C` erases it, `A` erases the whole fill, and `B` starts a new fill two
  cells further left, which is three cells longer when it gets back and so in
  `C` again;
- `B` turns, runs back over the fill and starts a new one from the cell
  beyond; the old fill is now a block of ones in the way of a fill in `C`,
  and the case above takes one cell of it a time. `k` ones become a fill of
  `3k + 1`. This is the multiplication of 23.7.

With a left half-tape `1^k` and then blanks every case leaves a fill at the
next cell of the right half-tape, so by induction on the right half-tape the
machine halts or fills blanks for ever.

- Exempt set: `ABCD:1*[.].*`. Closed set: `B`, `C` or `D` on a blank with
  blanks to the right (3 × 2 side states). Rank: 4 levels, found in 0.01 s.
- `Hard/M11.lean`: `block` is the multiplication, by induction over the
  block; `settles_fill` the induction on the right half-tape;
  `exempt_settles`; `decided`.

The rank is what deals with a left half-tape that is not a block of ones: a
new fill starts two cells into it each time.

### 24.2 #32 `---1LB_0RC0RB_0RD1RC_1LD1LA` **[L]**

`D` fills blanks with ones, moving left, until it meets a one. Then `A`
looks at the next cell and `B` at the one after:

- `0`: `A` halts;
- `1 1`: `B` erases both, the one `D` met and every one right of it, `C` and
  `D` step two cells past the end and `D` fills all of it again: three cells
  of the block on the left are gone, the fill is six longer;
- `1 0`: `B` turns, `C` runs right over the ones and `D` comes back as a fill
  of two; the fill of `n` cells is now a block of `n + 2` ones. This is the
  free round.

With a block of `m` ones left of the head (a blank beyond it) and a fill of
`n`, with blanks to its right: `(m, n) ↦ (m − 3, n + 6)` down to `m < 3`;
`m = 1` halts, `m = 0` lets the fill through to what lies beyond the block,
`m = 3j + 2` restarts as `(n + 6j + 2, 2)`. From `n = 2` that is
`3(2j + 1) + 1`, which halts. So a restart from a fill of two is never
followed by another, at most two restarts happen in a row, and the block is
passed or the machine halts. Induction on the left half-tape gives every
fill. (23.7 writes the same rule with the head cell counted in `m`.)

- Exempt set: `ABCD:.*[.]1*`, the right half-tape a block of ones. Closed
  set: `D` on a blank with blanks to its left (2 × 3 side states). Rank: 4
  levels, found at once.
- `Hard/M32.lean`: `round`, `restart`, `reduce` (the rounds, by induction
  over the block), `block` (the residues and the two restarts),
  `settles_fill`, `exempt_settles`, `decided`.

The three exempt sets of 23.7 were starts of rounds with any left
half-tape and the right one unconstrained beyond three or four cells; the
rank then had the multiplication to explain.

### 24.3 #36 `1LB---_1LC1RD_1LA0RC_1RB0RB` **[L]**

`A`, `B`, `C` in turn fill blanks with ones, moving left. At the first one
the fill meets, with `k` ones behind it and blanks beyond them:

- `A` halts;
- `C` erases it and the whole fill, turns at the first blank and fills
  again, two cells longer;
- `B` turns; `D` and `B` run right over the fill and `D` erases every other
  one. `k` odd: `B` finds the blank past the end, `C` and `A` step back and
  `A` is on a one, halt. `k = 2j`: `D` finds it, and the machine comes back
  as a fill of three in `C` in front of `j` pairs `1 0` and the one `B`
  turned at; `C` takes a pair and three more cells at a time, and the fill
  is `3j + 5` cells, in `B`, at the cell beyond that one.

So `k ↦ 3k/2 + 5` for `k` even (23.7's `(3n + 7)/2` with `n = k + 1`), one
multiplication for each one of the left half-tape that a fill meets in `B`.
The fuel is the left half-tape itself: every event takes a cell of it, so
the induction is on its length and needs no valuation.

- Exempt set: `ABCD:.*[.]1*`. Closed set: `A`, `B`, `C` running left over
  blanks, with or without one single one ahead that `C` will reach (5 × 3
  side states). Rank: 4 levels, found at once.
- `Hard/M36.lean`: `zig` (the run of `D` and `B`, by induction over the
  pairs), `absorb` (the pairs taken back, by induction), `mult`,
  `halts_odd`, `settles_fill`, `exempt_settles`, `decided`.

### 24.4 #5 `---0LB_1LC0LC_0LD0LA_1RD1RB` **[L]**

`D` fills blanks with ones, moving right. At the first one it meets, `B`
steps one cell past it and flips that cell, and `C`, `A`, `B` in turn erase
the one and the whole fill on their way back. With blanks left of the fill
of `z` cells:

- `z ≡ 0 (mod 3)`: `A` reaches the blanks and halts;
- `z ≡ 2`: `C` does, and `D` starts a new fill two cells further left, which
  is `z + 3` cells when it gets back to the cell `B` flipped;
- `z ≡ 1`: `B` does and writes a one; `D` starts a fill of two behind it,
  which meets that one with the `z + 1` cells just erased as a gap beyond it.
  Each blank of a gap is the case `z ≡ 2` once (the one moves a cell right,
  the fill grows by three), so the fill is `3z + 5` cells at the end of the
  gap, and one more round puts the flipped cell back. This is 23.7's
  `z ↦ 3z + c`.

Every case takes a cell of the right half-tape. At its end the machine runs
right for ever, over blanks or pushing a last one ahead of it.

- Exempt set: `ABCD:1*[.].*`. Closed set: the one the default search finds,
  127 × 15 side states. The argument needs three facts about it, each a
  `decide`: it holds `D` on the blank past the end of the tape behind any
  block of ones, and `D` on a last one behind a block of `3j + 1` or
  `3j + 2`. The classes of `1^z` in the left automaton are `0, 1, 3, 7, 1,
  3, 7, …`, and nothing else leads to them (`dL_pre`, 254 cases), which is
  how a class of the exempt set is turned back into a tape. Rank: 4 levels,
  39 s to find; the module builds in 40 s.
- `Hard/M5.lean`: `erase`, `back0`/`back1`/`back2` (the three residues),
  `gap` (by induction over the gap), `mult`, `settles_fill`,
  `exempt_settles`, `decided`.

"The other side has many words" (23.7) is the left half-tape, which the
erasing states rewrite. With the exempt set on that side the many words are
the rank's business, and the search has no trouble with them.

### 24.5 #18 `---0LB_0RC1LD_1LB1RC_1LC1LA` **[L]**

`C` runs right over ones and fills the first 0. Then a *pass* runs left over
the ones behind that cell: `B` and `D` keep theirs, `A` erases its own, so
every third cell is erased. At the first 0 the pass meets, the *wall*, with
`j` ones between it and the cell that was filled:

- `j ≡ 2 (mod 3)`: `A` is on the wall and halts;
- `j ≡ 0`: `B` is on the wall and turns. The erased cells are the digits of a
  binary counter, lowest next to the wall: `C` fills the first 0 digit and
  the pass erases the digits below it. After about `2^(j/3)` passes every
  digit is 1 and `C` leaves the block to the right, with `j + 1` ones behind
  it. This is the doubling of `4x2-open.md` (4,056, 8,148, 16,336, …);
- `j ≡ 1`: `D` is on the wall and fills it, and `C` looks at the cell beyond.
  On a 1 it turns back at once: the old wall is now inside the block, the
  cells the pass erased are digits of a counter that starts three cells
  left of the old wall, and the next wall is the next 0 of the left
  half-tape. On a 0 it fills that too and the pass goes on from the cell
  beyond, as if it had started there. With nothing beyond the wall the block
  grows by two cells on the left, counts, and `C` leaves it with `j + 3`
  ones behind.

So the right half-tape is read a cell at a time (a 1 is one more cell of the
block, a 0 is a pass), with a counter run to its end between two cells; and
the left half-tape beyond the wall gets shorter every time `D` meets a wall,
while the right one gets longer by what the pass erased. With the left
half-tape blank the machine halts exactly when some pass finds `j ≡ 2`, and
after the right half-tape is used up `j` goes `0, 1, 1, 1, …`: it never
halts.

- **Tried first, no rank:** the exempt sets of 24.1 to 24.4, `ABCD:.*[.]1*`
  (33 transitions left over 27 × 8 side states, 17 levels), `ABCD:1*[.].*`
  (415 left, 31 × 4) and `ABCD:.*[.]` (33 left, 27 × 5), 30 to 40 s each.
  Neither half-tape has a simple form that the run keeps: the pass writes
  digits to the right of the head and the walls are 0s anywhere on the
  left, so a rank outside such a set still has the counter to follow, with
  a wall that moves.
- **Exempt set: `C:.*[.].*`,** every configuration in state `C`. The rank
  search takes 0.4 s: 2 levels, which say only that a run gets to `C`.
  Closed set: 27 × 4 side states; the right half-tape is blanks and groups
  `x11` (a digit and its two ones) with at most two more ones next to the
  head. The argument needs one fact about it: it holds `C` on a blank tape
  behind a block of `j ≢ 2` ones (`closed_blank`; the classes of `1^j` are
  `0, 1, 2, 4, 1, 2, 4, …`).
- `Hard/M18.lean`: `pass`; `count`, the counter run to its end, with `a`
  digits below the head all 1 and `k` at and above it all 0, by induction on
  `a + k` and inside it on `k` (the digits below are cleared and counted up
  again before the head gets one digit further); `halt2`, `countP`, `wall`,
  `wall_one`, `wall_zero`, `wall_nil` for the cases above;
  `settles_blank`, the blank left half-tape, by induction on the right
  half-tape; `settles_C`, the same with a wall, given what happens when `D`
  meets that wall; `settles_wall`, which gives it by induction on the
  length of the left half-tape beyond the wall; `exempt_settles`;
  `decided`.

That is the whole machine done by hand, with the certificate left to carry
the closed set and the bookkeeping between visits to `C`. It is the far end
of the trade of this section: the broader the exempt set, the less the rank
has to explain and the more the argument does. What made the argument short
here is that every visit to `C` has one of three forms and the measure is
plain (the left half-tape beyond the wall, then the right half-tape); the
exponential run of the counter is one lemma and no part of the measure.

An `omega` call with a hypothesis `j % 3 ≠ 2` brought `Classical.choice`
into `closed_blank`; the hypothesis is now `j % 3 = 0 ∨ j % 3 = 1`.

### 24.6 The free loop `---1LB_0RC0RB_0LD1RC_1LD1LA` **[L]**

#32 with `C0 → 0LD` (23.5). `D` fills blanks with ones, moving left, until
it meets a one; `A` looks at the next cell and `B` at the one after, as in
24.2:

- `0`: `A` halts;
- `1 1`: `B` erases both, the one `D` met and every one right of it, `C`
  turns at the cell past the end and `D` fills all of it again: three cells
  of the block on the left are gone, the fill is four longer;
- `1 0`: `B` turns, `C` runs right over the ones, turns at the end, and `D`
  starts again on the last of them: the fill of `n` cells is a block of
  `n + 2` ones met by a fill of none. This is the free round.

A block of `m` ones met by a fill of none: `m = 3j` lets the fill through,
`m = 3j + 1` halts, `m = 3j + 2` comes back as `4j + 2` met by a fill of
none. So `u = m − 2` is multiplied by `4/3` while 3 divides it, and the run
of free rounds ends after `v_3(u)` of them. `u = 0` is a cycle of the
machine (`D` on the first of `1 1 0`, blanks to the right), the one case
that never halts with something left on the left; 23.5 had this as "`D`
runs left for ever", which is what the cycle looks like from the block rule.

- Exempt set: `D:.*[.]1*`, `D` on any cell with a block of ones and then
  blanks to its right. Rank: 4 levels, 0.5 s. (`ABCD:.*[.]1*` gives a rank
  too, but `C` on a 0 then hands `D` a right half-tape `0 1^k`, which is not
  a fill; the smaller set avoids the case and the rank does not mind.)
  Closed set: 20 × 21 side states. Two facts about it are used: it holds `D`
  on a blank with blanks to the left, and the cycle. The classes of `1^k` on
  the right are `0, 1, 3, 7, 12, 12, …` and nothing else leads to them.
- `Hard/Free7.lean`: `round`, `restart`, `reduce`; `block`, with the
  valuation inside it (`val`, by induction on a power of 3 that does not
  divide `u`, from `three_pow_dvd_of_four_mul`); `settles_fill`, by
  induction on the left half-tape; `exempt_settles`; `decided`.

The modules of the three free loops are `Free5`, `Free6` and `Free7`: they
are the fifth to seventh halting free loops known (23.5), after #2, #4, the
fourth of section 6 and #27.

### 24.7 The free loops `---0LB_0RC1LA_1RD1RC_1LB1LD` and `---1LB_0RC0LA_1RD1RC_1LB1LD` **[L]**

The two differ in which of `A` and `B` erases on the way left, and the
argument is the same. Take `C` on the blank past the right end of a block of
`n` ones on a tape that is otherwise blank, `Z n`. `C` and `D` write two
more ones, and `B` and `A` go back over the block two cells at a time, one
keeping its one and the other erasing.

- `n` even: `A` comes to the blank at the far end and halts.
- `n` odd: `B` does, with every other cell of the block erased. Then `B`
  turns on the blank, `C` runs right to the first erased cell and fills it,
  `D` runs back to the blank and fills that, and `B` is on the next blank:
  one cell restored and one added on the left, `(n + 1)/2` times. Then `C`
  runs to the right end: `Z n → Z ((3n + 5)/2)`.

So `n + 5` is multiplied by `3/2`, and the loop halts after `v_2(n + 5)`
rounds. From `Z 27`: 43, 67, 103, 157, 238, halt at step 34,319, which is
the run of 23.5 from `A: 1^19`. There the block was measured from inside
and the invariant had a term that grows with the round (`y = x + 2k + 4`);
counted whole, from the blank on its left to the right end, the round has
no such term.

- Exempt set: `C:1*[0]`, the configurations `Z n` and nothing else: the cut
  of the loop, as in `M4N2Free.lean`. Rank: 10 levels for the first machine
  and 8 for the second, 0.01 s each. Every broader set tried gives a rank
  too (`C:1*[.].*`, `C:.*[.]1*`, either half-tape a block of ones in any
  state, any one state), in 2 to 9 levels.
- **The closed set is empty: every run of either machine halts**, from
  every state and every finite tape. `halts_all` says so in the kernel.
  #42 and #46, their siblings by one instruction, have an empty closed set
  too (23.7).
- `Hard/Free56.lean`, for both tables (`machine b`, where `A` on 1 writes `b`
  and `B` writes `!b`): `pass`, `halt_even`, `back_odd`, `restore`,
  `restores`, `round`; `halts_Z`, by induction on a power of 2 that does not
  divide `n + 5` (`two_pow_dvd_of_three_mul`); `exempt_settles`; `halts_all`
  over a rank. `Hard/Free5.lean` and `Hard/Free6.lean` hold each table's
  emitted rank, `decided` and `halts_all` (merged 2026-12-31).

With a block of ones on the left and anything on the right the run reads
the right half-tape in pieces: a `1` is one more cell of the block, `0 1`
is three more (`D` fills a blank on the left on its way back), `0 0` is a
round, and the blanks at the end are the free loop **[H]**; checked by
simulation for `n ≤ 8` and every continuation of at most four cells
**[N]**. The modules do not need this: the rank covers it.

### 24.8 The eight together

| Machine | Exempt set | Closed set | Rank | The argument about the machine |
|---|---|---|---|---|
| #11 | `ABCD:1*[.].*` | 3 × 2 | 4 levels | induction on the right half-tape; `k ↦ 3k + 1` by induction over a block |
| #32 | `ABCD:.*[.]1*` | 2 × 3 | 4 | induction on the left half-tape; a restart from a fill of two halts |
| #36 | `ABCD:.*[.]1*` | 5 × 3 | 4 | induction on the left half-tape, which is the fuel of the `3/2` round |
| #5 | `ABCD:1*[.].*` | 127 × 15 | 4 | induction on the right half-tape; a gap used up one blank a round |
| #18 | `C:.*[.].*` | 27 × 4 | 2 | the whole machine: the left half-tape beyond the wall, then the right half-tape; the counter is one lemma |
| `---1LB_0RC0RB_0LD1RC_1LD1LA` | `D:.*[.]1*` | 20 × 21 | 4 | induction on the left half-tape; `u ↦ 4u/3` ended by `v_3`, a cycle at `u = 0` |
| `---0LB_0RC1LA_1RD1RC_1LB1LD` | `C:1*[0]` | empty | 10 | `n + 5 ↦ 3(n + 5)/2` ended by `v_2` |
| `---1LB_0RC0LA_1RD1RC_1LB1LD` | `C:1*[0]` | empty | 8 | the same |

All eight: `decided : MachineDecidedBy machine decider` from every state and
every finite tape, with `propext` and `Quot.sound` under the theorem and
under the decider. With these the 34 special machines of 23.7 are all
decided, and so are the seven halting free loops known.

What the exempt set has to be is not one thing. Three kinds worked:

- **a side in its simple form** (24.1 to 24.4, 24.6): when one half-tape is
  the machine's working store and the other is read once. The exempt set is
  the working side as a block of ones, in every state or in the state that
  works on it, and the argument is an induction on the side that is read;
- **a state** (24.5): when both half-tapes are read and neither stays
  simple. The argument is then the whole machine, and it is short only if
  the visits to that state have few forms and a plain measure;
- **the cut of a loop** (24.7): when the rank can deal with everything but
  a round that multiplies, which is the case of `M4N2Free.lean`.

The order to try them in is from the thin end: the cut of the loop if there
is one, then a side, then a state. Each probe is a rank search of under a
minute, and a search that leaves transitions says the set is too small more
often than that the machine is hard. No lemma general enough to state
apart from the machines fell out. The eight modules share a skeleton (the
classes of a block of ones in the side automata, the step lemmas, an
induction on a half-tape with a block rule inside), and Lemma I of 23.6 is
its shape for integer slopes, but each block rule is the machine's own.

Run for this section, all here on 2026-12-25 and nothing longer than a
minute: `utmost rank` with an exempt set on the eight machines (about 35
probes; the longest is #5's at 39 s), `docket` once on #18, traces and
small simulations of the macro rules before each was proved
(`C:[0]000000001` for #18; the wall and counter rules for `k ≤ 3` and all
words of at most three cells; the reading rules of 24.7), `lake build` of
each module by name (#5 40
s, the third free loop 11 s, the others about a second), `#print axioms` on
each `decided`, `decider` and on the two `halts_all`. Nothing under `src/`
changed.
