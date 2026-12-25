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
| | … it is in the three-state core | 86,758 | 0.2% | **[Lit]** (`(3, 2)`) |
| B | **Strongly connected** | 9,991,252 | 17.9% | |
| B1 | `OneSided`: no cycle of states moves the head left on balance, or none right | 3,973,972 | 7.1% | **[L]** |
| B2 | `Fenced` (with `BlankKept`): the written part of the tape cannot grow | 1,034,001 | 1.8% | **[L]** |
| B3 | `OneInk`: every instruction writes the same non-blank symbol | 49,728 | 0.1% | **[L]** |
| B4 | `Pushdown`: every instruction moving one way writes a blank | 810,760 | 1.4% | **[L]** |
| B5 | `Sustained`: cells the machine has visited cannot carry the head left for ever, or not right | 1,569,289 | 2.8% | **[L]** |
| B6 | `OneTurn`: a single instruction in one direction | 35,107 | 0.1% | **[Lit]** |
| B7 | `Margin`: the cells beyond the input, on either side, only ever hold one of finitely many words (section 10) | 1,999,873 | 3.6% | **[H]** |
| B8 | `Typed`: on each side those cells hold finitely many words, or words of finitely many types that fix how the margin answers the head (section 11) | 282,476 | 0.5% | **[H]** |
| B9 | **Core** | 236,046 | 0.4% | open |

Read downward, each case holds what the cases above it did not take. So:

- settled with nothing taken from the literature: 55,489,645 orbits (99.2%);
- settled if `(3, 2)` and the single-instruction theorem are granted:
  55,722,507 (99.6%);
- open: **236,046 strongly connected four-state machines (0.4%)**.

Until section 10 (2026-12-25) the core was the 2,518,395 machines that B1 to
B6 leave; sections 4 to 8 were written about that core and keep its numbers.
Sections 10 onward are about what `Margin` and `Typed` leave.

None of this moves the cell. A1 is in the kernel, and so are the five
families of section 3 (B1 to B5), each as a `Utmost.Family` for any number of
states and symbols (2026-12-25; section 3 says where each Lean statement
differs from the hand argument). The count of machines a family takes is
still the tool's: the kernel has each theorem, not a table of the class. The
Lean tests accept the same machines as the tool's on every orbit of `(3, 2)`
and on 130,000 random tables of four classes (section 9). Not yet done:
joining the families to the reduction of section 1, so that A2 and B1 to B5
become one theorem about `(4, 2)`. The families of sections 10 and 11 (B7 and
B8) are hand proofs and differ from B1 to B6 in kind: the property is not
read off the table at a glance. The tool builds a finite table for the
machine and checks it, and the hand argument is that a table which passes
the check decides the machine. The core is open.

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

### 3.6 `OneTurn` **[Lit]**

Two symbols and a single left-moving instruction. If it is not a self-loop,
3.1 applies. If it is, the claim is Pavlotskaya's theorem that a two-symbol
machine with one left instruction has a decidable halting problem. I have not
read the proof and did not reprove it. After the cases above it is needed for
35,107 four-state and 333 three-state orbits.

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
   for any `m` and `n`. What is left of this step is assembly: `Family.or` of
   the five, then `Family.reduce` and `M4N2.decidedBy_of_cores` with that
   family on three and on four states, so that the kernel's theorem reads
   "`(4, 2)` is decided once the cores are". By the tool's count that is
   93.1% of the class. Each soundness proof uses `Classical.choice`; the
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
