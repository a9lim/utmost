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
| | … it is in the three-state core | 1,193,833 | 2.1% | **[Lit]** (`(3, 2)`) |
| B | **Strongly connected** | 9,991,252 | 17.9% | |
| B1 | `OneSided`: no cycle of states moves the head left on balance, or none right | 3,973,972 | 7.1% | **[L]** |
| B2 | `Fenced` (with `BlankKept`): the written part of the tape cannot grow | 1,034,001 | 1.8% | **[L]** |
| B3 | `OneInk`: every instruction writes the same non-blank symbol | 49,728 | 0.1% | **[L]** |
| B4 | `Pushdown`: every instruction moving one way writes a blank | 810,760 | 1.4% | **[L]** |
| B5 | `Sustained`: cells the machine has visited cannot carry the head left for ever, or not right | 1,569,289 | 2.8% | **[L]** |
| B6 | `OneTurn`: a single instruction in one direction | 35,107 | 0.1% | **[Lit]** |
| B7 | **Core** | 2,518,395 | 4.5% | open |

Read downward, each case holds what the cases above it did not take. So:

- settled with nothing taken from the literature: 52,100,221 orbits (93.1%);
- settled if `(3, 2)` and the single-instruction theorem are granted:
  53,440,158 (95.5%);
- open: **2,518,395 strongly connected four-state machines (4.5%)**.

None of this moves the cell. A1 is in the kernel, and so are the five
families of section 3, each as a `Utmost.Family` for any number of states and
symbols (2026-12-25; section 3 says where each Lean statement differs from
the hand argument). The count of machines a family takes is still the
tool's: the kernel has each theorem, not a table of the class. The Lean
tests accept the same machines as the tool's on every orbit of `(3, 2)` and
on 130,000 random tables of four classes (section 9). Not yet done: joining
the families to the reduction of section 1, so that A2 and B1 to B5 become
one theorem about `(4, 2)`. The core is open.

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
| `---0LB_1RB0RC_1LD1RC_1RC0LA` | `y ↦ 3y/2`, `y = n + 4` even | `v_2(n + 4)` | `free4_decided_of_exempt`, given its induction |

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
**[N]**. The Lean proof of `hE` is not done; it is the induction of
`Loop.exempt_halts` in `M4N2Free.lean` with these three rules. Without the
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
