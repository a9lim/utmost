# Universal systems not yet tried at the five open cells, priced

Started 2026-12-28 (the "untried" lane). The question: which universal
systems, other than the tag and queue systems the repository already runs,
might a machine at `(12, 2)`, `(7, 3)`, `(4, 4)`, `(3, 7)` or `(2, 12)` run
with the halt for free, and what would each cost in entries? Then the
cheapest one or two pursued.

Budgets: `(12, 2)` and `(2, 12)` 24 entries, `(7, 3)` and `(3, 7)` 21,
`(4, 4)` 16, the halt included (so at most 23, 20 and 15 instructions).

Marks: **[ran]**, **[hand]**, **[read]** (a source opened here),
**[summary]** (a search tool's summary only), **[open]**, **[dead]** (with
the point where it broke). Scripts in [`scripts/untried/`](scripts/untried/).

## Where it stands

- **No untried system fits any of the five cells**, and none comes within
  an entry. Every candidate breaks on one of three floors, set by where its
  program comes from (section 1): read through a pointer (the pre-2023
  antichain is that frontier, 6 to 12 instructions above every open cell),
  hard-wired (a table here describes at most 81 to 135 bits, and no
  universal system in the standard model is known that small), or driven
  by a register (the cheapest program known, and the universal systems it
  can drive with two command letters are exactly the ones already tried).
- **The table** (section 2) prices about thirty systems, including ones
  new to the repository: ais523's Acyclic Tag, Fusion Tag, An Odd Rewriting
  System, 2C and the near-Turing machine, the BIX Queue subsets beyond Grill
  Tag, UT19 (the smallest universal 2-tag system, 19 symbols), lag systems,
  circular Post machines, Margenstern's 11-state CA (strongly universal,
  halting on a fixed point), Schroeder's address queue (`U20`) at the
  21-entry cells, Wolfram's `(2, 3)` with a made background, Langton's ant.
- **Pursued** (section 4): `U20`'s system, the one proved system whose
  count (20 and a halt) equals the `(7, 3)`/`(3, 7)` budget, priced by its
  jobs: out at `(7, 3)` by symbols, about 26 at `(3, 7)` by roles **[hand]**.
  ais523's `a t fd` (cyclic tag with productions `1^k 0`, suspected
  universal, unproved) is a two-letter command stream that differs from
  Grill Tag only in what the `1`-command appends (`1` against `0 1`)
  **[ran]**, so a register can drive it; on the `(7, 3)` and `(3, 7)` layouts
  it costs what Grill Tag costs **[hand]**.
- **What would move a cell**, as far as systems go (section 5): a proof for
  one of the repository's own 20-and-a-halt systems (the variant lanes'
  question), a programmable periodic command source cheaper than ais523's
  register, or Rule 110 on finite rows. The literature offers none of the
  three.

## 1. Where the price comes from [hand]

A universal machine pays for three things: a **program** (where the next
instruction of the simulated system comes from), **data operations** (what
the system does to its store), and the **halt**. The program dominates, and
the systems split by how they get it:

**P3, through a pointer.** The program sits on the tape and the machine
walks to the current entry, marks how far it got, and restores the marks:
2-tag and bi-tag universal machines, counter machines and generalized
Collatz functions read from the tape, Acyclic Tag's table, Wang's jumps,
Schroeder's address bank. The frontier of this family is the antichain
before 2023, which the repository's baselines run:

| cell | machine | instructions | open cell below it | allowed there | short by |
|---|---|---:|---|---:|---:|
| `(15, 2)` | Neary–Woods, bi-tag | 29 | `(12, 2)` | 23 | 6 |
| `(9, 3)` | Neary–Woods, bi-tag | 26 | `(7, 3)` | 20 | 6 |
| `(6, 4)`, `(4, 6)` | Neary–Woods; Rogozhin, 2-tag | 23, 22 | `(4, 4)` | 15 | 7–8 |
| `(5, 5)` | Schroeder `U20`, address queue | 20 | `(4, 4)` | 15 | 5 |
| `(3, 9)` | Kudlek–Rogozhin, 2-tag | 26 | `(3, 7)` | 20 | 6 |
| `(2, 18)` | Rogozhin, 2-tag | 35 | `(2, 12)` | 23 | 12 |

(Counts from `baselines.md` and the `U20` paper.) Every P3 system starts
there. `U20` is the one P3 table that beats its cell's old count, by two
instructions, and it is priced at the 21-entry cells in section 4.

**P1, hard-wired.** The system is fixed in the table and the input is only
data. Then the table has to describe it: a table at `(m, n)` has
`(2mn + 1)^(mn)` forms, which is 135 bits at `(12, 2)` and `(2, 12)`, 114
at `(7, 3)` and `(3, 7)`, and 81 at `(4, 4)` (before symmetry, which only
lowers it). The universal systems known in the standard model that are that
small are the antichain machines themselves. The small ones that are
universal in other models are Rule 110 (8 bits, periodic backgrounds) and
Wolfram's `(2, 3)` (non-periodic background). The rest of the systems
this small are the open Collatz-type ones (De Mol's three-symbol 2-tag
system for `3x + 1`, Post's `{00, 1101}`, `IPQ44`'s and CQ's queues).
`collatz-route.md` §1 makes the same count for generalized Collatz
functions.

**P2, a register.** A periodic, data-independent stream of two command
letters from ais523's prefix-XOR register (or haskallcurry's and `PQ54`'s
relatives): 5 entries at `(2, 13)`, about 6 at three symbols, 8 at two, 10
plus two exits on `FOLD`'s `(7, 3)` layout, no pointer and no restore.
Everything below the old antichain runs on it. A register system needs its
commands in two letters, ordered data (a queue: `collatz-route.md` §4), and
a push whose choice depends on the data. The proven systems of that shape
are Grill Tag (with Genera Tag and the word queue behind it), the bit queue
and the parity queue, all tried at every open cell: one entry short at
`(7, 3)`, `(3, 7)` and `(12, 2)`, one symbol short at `(2, 12)`, and at
`(4, 4)` every register-driven queue table is forced onto `IPQ44`'s system
(`4x4-design.md`).

So an untried system can help only if it is (a) a P2 system with a
universality proof and a cheaper data side than these, (b) a P1 system of
under about 100 bits that is universal in the standard model, or (c) a P3
design that beats the old antichain by six or more. The literature
(section 3) has no instance of any of the three.

## 2. The table

Prices are entries at the open cells, the halt included. "No gain" means
it costs at least as much as a system already tried there.

| system | program | universal? | natural halt | price | verdict |
|---|---|---|---|---|---|
| 2-tag with a halting letter (Post; Cocke–Minsky; Rogozhin) | P3 | yes | halting letter at the front: region adjacency, free | the old antichain: 6 to 12 over | **[dead]** by the P3 floor |
| UT19 (ais523, 2023): a fixed 2-tag system, 19 letters, productions up to 4 | P1 | yes (via Brainpocalypse II) | letter `H` (or `|w| < 2`, or empty) | productions alone about 40 letters of 19, ~170 bits; a machine carries 17 non-empty productions to the end, far over 24 | **[dead]** by description |
| TS(3, 2), De Mol's `a → bc, b → a, c → aaa` and kin | P1 | open (`3x + 1`) | empty word | Madison's machines: `(2, 7)`, `(3, 4)`, `(4, 3)`, `(7, 2)` | Collatz side, not universality |
| Lag systems (Wang 1963): read 2, delete 1 | P1 / P3 | yes (2-lag from Shepherdson–Sturgis machines; alphabet depends on the machine) | short word or undefined prefix | at least a 2-tag interpreter's, plus a second look | **[dead]** |
| Post normal / canonical systems | P3 | yes | no rule applies | `collatz-route.md` §3 | **[dead]** |
| Bitwise cyclic tag (r.e.s. 2005): `0`, `10`, `11` | P2 | yes (Cook) | empty data | three command letters on a two-letter register; with the front carried it is the gated bit queue (`X37`: 21 at `(3, 7)`, no halt) | no gain |
| BIX Queue subsets (ais523 2019): 45 Core two-command languages | P2 | only `a vd vt` (Grill Tag, 2023) proved among Core; `da f t` is cyclic tag; `a t fd` suspected; `a c fd td` weakly, with no way to halt; `a f td` bounded | `a` on an empty queue | Grill Tag's or more (section 4.2); already read in `grill/recut-2-symbols.md` §8.1 | no gain |
| Echo Tag (ais523 2018) | P2 | `n ≥ 68` proved, `n = 2` open | empty queue | `n = 68` is three command letters again (a dequeue and 68 conditional appends of one bit); `n = 2` in `echo2.md` and `recut-2-symbols.md` §8.2 (16 states by count, and unproved) | no gain |
| Notwise cyclic tag (`1`, `0`, `,`) | P2 | claimed on a stub page, no proof given | empty | three command letters | **[dead]** (unproved) |
| Acyclic Tag (ais523 2019): table, pointer moved by `+`/`-`, `^` copies an entry | P3 | yes | empty command queue | a pointer into a table and a copy of an entry per `^`: the 2-tag machine's index, copy and restore | **[dead]** by the P3 floor |
| Fusion Tag (ais523 2018): `^` pops `n` and jumps to instruction `n` | P3 | yes | running off the program | a jump by a unary offset is a pointer | **[dead]** |
| Clockwise machines (Neary–Woods 2007) | P3 | yes | halting state | the queue made explicit, `no-shuttle.md` §4 | **[dead]** |
| Circular Post machines (Kudlek–Rogozhin 2001; Alhazov–Kudlek–Rogozhin 2002: universal `CPM0` at `(4, 11)`, `(5, 8)`, `(6, 6)`, ..., `(34, 2)`) | P1 of a P3 | yes | halting state | the smallest universal one has 36 or more pairs in its own model, and each append is a carrier trip on a line | **[dead]** |
| Wang B-machine (1957) | P3 | yes | end of program | a program counter and a data head on one tape, jumps found by search | **[dead]** |
| Register machines (Minsky; Korec 1996 `U22`, 8 registers, 22 instructions) | P3 | yes | `HALT` | `collatz-route.md` §3 | **[dead]** |
| Generalized Collatz functions, FRACTRAN | P1 / P3 | yes (modulus 144, Schroeder) | halting row | hard-wired 144 states; read from the tape, the `(15, 11)` interpreter (`collatz-route.md`) | **[dead]** |
| Waterfall model, Delta Relay, I/D machine (ais523) | P3 | yes (I/D has no halt) | a halting clock zeroes | the zero-trigger adds a whole row of the matrix: a pointer and a copy | **[dead]** |
| Schroeder's address queue (`U20`, 2026) | P3 | yes, in Lean | undefined `(D, d)`, at the header's `d d` (region adjacency) | 20 and a halt in `(5, 5)`; `(7, 3)` out by symbols, `(3, 7)` about 26, `(4, 4)` out (section 4.1) | **[dead]** |
| An Odd Rewriting System (ais523 2018) | P1 | yes (via 01-2C), exponential slowdown | exactly one halt symbol | the pass is a prefix parity, the register's own operation, but every symbol becomes a word, and the construction's alphabet holds state machines remembering `2s` off-cycles | **[dead]** by description |
| 2C, Couplet 2C, 01-2C, near-Turing machine (ais523 2018, 2024) | P1 | yes, through cellular automata whose backgrounds are made by extra letters | a `$` appears | the letters that make Cook's backgrounds are the cost; the cheap core is Rule 110 from one cell | Rule 110 lanes |
| Margenstern 2013, 11 states, radius 1 | P1 | strongly universal from finite configurations | a fixed point | a sweep carrying two old cells: about 121 states, or 11 states over 121 letters | **[dead]** by size |
| Lindgren–Nordahl, Albert–Čulík, Smith III, Ollinger–Richard | P1 | periodic backgrounds, or 9 to 40 states | | `no-shuttle.md` §6 | **[dead]** |
| Rule 110 | P1 | periodic backgrounds; finite rows open | none of its own | `R110F` 12 at `(4, 3)`; the detector is the cost | three running lanes |
| Wolfram's `(2, 3)` (Smith 2007) | P1, 6 entries | from a non-periodic infinite background; a finite tape runs a cyclic tag system only for a step count fixed in the encoding, and then the head leaves the region to the right, halted emulation or not **[read]** | none | a made background needs a lazy generator for a growing non-periodic word (a copy mechanism), a halt needs a detector for a machine that never stops, and the variant that would need is not proved; the finite form's exit is a timer, not a halt, since choosing the step count would decide halting | **[dead]** |
| Langton's ant, turmites | P1 | prediction P-hard; universality from a finite configuration open | none | a vertical move on a folded grid is a walk of unbounded length | **[dead]** |
| Reversible machines (Morita; Yokoyama 2026: `(4, 38)` ... `(9, 8)`, `(10, 7)`, `(85, 2)`) | P3 | yes | halting state | larger than the irreversible antichain; no new system (they run cyclic tag) | **[dead]** |
| Semi-Thue, three rules (Matiyasevich–Sénizergues) | — | undecidable termination, nondeterministic | no rule applies | a deterministic strategy is another system, with no proof | **[dead]** |
| Self BCT (r.e.s. 2006), Tiny Tag (bbchallenge 2025), self-modifying TM (Hakerh400) | P1, self-describing | unknown | empty | Self BCT's instruction pointer moves through the data it consumes, a mark to carry; nothing proved | **[dead]** (unproved) |
| Globe (ais523 2025, in progress), Fading Shout (2026, fixed-multiplier Collatz) | — | in progress / Collatz-like | | | out of scope |
| Binary tag (Neary 2015), guarded binary tag (Halava–Salo 2026) | P2 / P3 | yes | short word | `binary-tag.md` | retired there |
| `IPQ44`, CQ, `N0`, `N1`, `M0`, `M1`, `V37b`, strict Grill Tag | P2 (`IPQ44`: self-describing) | open, most look unlikely | empty queue or a forbidden read | they fit (that is why they exist) | the variant and core lanes |

What the brief's list became:

- *Tag systems that halt on the empty word or a halting letter.* The halt
  is free in every convention the literature uses (UT19's page lists four:
  a halting letter expanded, `|w| < 2`, empty with the deletion phase kept,
  empty with it reset). The program is what costs: P3 or P1. On the
  register systems the halting convention cannot buy an entry either: the
  parity queue's groups all end with a push, so "halt at a push on an
  empty queue" is the same as "halt at a pop on an empty queue", and in
  `FH73`, `T37PQ` and `sep12` the entry that would read the empty front at
  a push is the append entry itself, with every entry used in ordinary
  running (`13x2.md` §6.4 says the same of a halt at the pop that empties the queue) **[hand]**.
- *Cyclic tag variants.* BCT, Echo, the BIX subsets, Notwise, One-Instruction
  Cyclic Tag (a recoding of CT) and Grill Tag itself. Only Grill Tag is a
  proved two-letter system; the rest need three letters or are unproved.
- *Wang's machines, Minsky's machines, Conway's maps.* P3.
- *Reversible and two-dimensional systems.* No smaller system; folding a grid
  costs a counter per vertical step.
- *Clockwise machines, Post's normal systems.* The queue made explicit, and
  a tag system with longer matches.
- *Emptiness visible at the read point.* With three or more symbols the
  blank already does it, and the shortfall at `(7, 3)` and `(3, 7)` is
  elsewhere (`t12a-trick.md` §2; `grill/recut-7x3.md`: on `FOLD`'s layout
  any system that is not a counter costs 21 before the halt). With two
  symbols it needs a code whose letters all start with `1` (`T12a`'s
  `(1 | 1 0)*`) or a lookahead state; no proved system is built on such a
  code. Schroeder's `U20` adds one source of an idle entry to
  `free-halt.md`'s list: a two-state alternation over a region whose length
  parity is fixed arrives in a known phase (`U20`'s `E` exists only for
  that, so there it buys a restore, not a halt). It is trick 2 with a
  length-parity invariant, and `free-halt.md` §3's context counts already
  show no such idle read in the one-short tables.

## 3. Literature checked

Gemini scan `gm-20261228-221240-3f10` (it says it opened the esolangs
pages, De Mol 2009, Neary 2013/2015, the `U20` paper, Yokoyama 2026,
Ollinger–Richard, Margenstern 2013, the Alhazov–Kudlek–Rogozhin CPM paper,
all bbchallenge TMBR pages of 2025–2026) **[summary]**. Read myself from the
wiki source (`action=raw`, saved in the session scratch) **[read]**: An Odd
Rewriting System, BIX Queue Subset, Acyclic Tag, Fusion Tag, Notwise Cyclic
Tag, Lag system, Near-Turing machine, Globe, Bitwise Cyclic Tag (with Self
BCT), Echo Tag, Grill Tag, 2C, UT19, Fading Shout, I/D machine, Delta
Relay. `U20`'s paper from the prior-art lane's copy (sections 1–4).
Smith's `(2, 3)` proof (`wolframscience.com/prizes/tm23/TM23Proof.pdf`,
conjectures 0–4: the finite-step form and its initial conditions).

- **De Mol** (*On the boundaries of solvability and unsolvability in tag
  systems*, EPTCS 1, 2009, arXiv:0906.3329) **[summary]**: `TS(μ, 1)`
  decidable; binary 2-tag decidable; `TS(3, 2)` open, with her `3x + 1`
  system; Wang: decidable when every production is at least or at most the
  deletion number long. No small universal tag system beyond the
  Cocke–Minsky compiles (`TS(480, 2)` from the `(15, 2)`).
- **UT19** **[read]**: 19 letters `a ... r, H`, productions of length 0 to
  4, universal by compiling Brainpocalypse II; the halt by any of three of
  the four conventions.
- **BIX Queue Subset** **[read]**: 45 Core subsets. The page says the
  direct construction for `a c fd td` leaves the program no way to halt,
  because a queue that can both grow without bound and drain to empty is
  the hard thing to arrange. That is this repository's one-entry shortfall
  seen from the system side: growth and a reachable empty queue together
  are what a universal halting system needs.
- **Acyclic Tag, Fusion Tag** **[read]**: both are designed to be easy to
  implement in languages with restricted control flow, where a cyclic
  program is the costly part. On a Turing machine the costly part is the
  pointer, and both have one.
- **An Odd Rewriting System** **[read]**: each pass rewrites every symbol by
  the parity of odd symbols to its left, which is a prefix XOR; universal
  through 01-2C, and ais523 conjectures every construction is exponentially
  slow. As a program it is a large alphabet, so P1 over the bound.
- **Margenstern 2013** (arXiv:1304.6316) **[summary]**: 11 states, radius
  1, strongly universal from a finite configuration, halting on a fixed
  point; and Lindgren–Nordahl's 7-state CA is weakly universal only.
- **Schroeder `U20`** **[read]**: the address queue `b^(n_1) X ... b^z`,
  empty calls adding one to the tail, the restore by parity (section 4.1).
- Since 2025: no standard machine below the antichain posted anywhere the
  scan looked (as `prior-art-2026.md` found); bbchallenge has busy beavers
  for Post tag (`BB_PT`), cyclic tag (`BBCT(10) = 1,626,862`) and Tiny Tag,
  none of them universality results **[summary]**.

## 4. The cheapest two, pursued

### 4.1 `U20`'s address queue at 21 entries [read, hand] [dead]

`U20` is the only proved system I found whose table count, 20 instructions
and a halt, equals the `(7, 3)` and `(3, 7)` budget, so the price is all in
the shape. `4x5.md` gives its jobs: count 8 (`A` on all five symbols,
`B/b B/X B/g`), print `b` 5, print `X` 3, stop and rebuild 4. Its roles by
direction: two left-movers (`A` cleans and counts delimiters, `C` cleans and
stops at the first token `d`), and three right-movers (`B` marks and
carries "append `b`", `D` carries "append `X`", `E` the restore's
alternation partner, with `C` doing the restore's other phase).

- **`(7, 3)`: out by symbols.** The count marks consumed units and crossed
  delimiters (`g`, `c`) and the frames hold tokens (`d`); the blank doubles
  as the marked delimiter. Units, delimiters, their marked forms and the
  token are five classes, and with three symbols the marks have to be cell
  pairs, which doubles every walker: about ten states before anything
  else.
- **`(3, 7)`: about 26.** Three states have to cover five roles. `A` and
  `C` cannot merge: they differ on `d` (`A` cleans it, `C` stops on it) and
  on `X` (`A` turns at an untouched one, `C/X = XRC` belongs to the
  restore). The two carriers cannot merge without carrying their letter in
  the cell, and the restore's alternation needs two states or a phase
  letter. So at least two role splits move from states to symbols, each
  doubling a letter class that every state crosses, about six entries
  more than `U20`'s 20: 26 by this count, the size of the `(3, 9)`.
- **`(4, 4)`**: `4x5.md` §1 already has the 16-instruction skeleton, which
  counts, prints units and rebuilds but cannot print a terminator, so it
  iterates a map on addresses. Three instructions short.

### 4.2 `a t fd` as a register system [ran, hand]

ais523's `a t fd` (the BIX page: suspected universal, with no proof or
even an approach) is cyclic tag whose productions are `1^k 0`. With the front bit kept in the queue as the gate
until the end of its production, it is two commands:

    T: if the front is 1, enqueue 1
    Z: if the front is 1, enqueue 0; dequeue the front
    (halt when either finds the queue empty)

with the program `k_1, k_2, ...` written `T^(k_1) Z T^(k_2) Z ...`.
[`scripts/untried/bix_atfd.py`](scripts/untried/bix_atfd.py) checks this
against the BIX semantics: 20,000 random programs (1 to 8 productions, `k`
up to 4) and queues, the queue equal at every production boundary and the
halt at the same production, 5,765 of them halting **[ran]**. Grill Tag in
the same form is `11`: "if the front is 1, enqueue `0 1`" and `10` = `Z`
(the same script checks both two-command forms against plain cyclic tag on
`0 (1 0)^k` and `1^k 0`, 20,000 runs each **[ran]**). So `a t fd` is Grill
Tag with the `1`-command appending one cell instead of two.

**Price [hand].** The one-cell append does not help where the cells are
tight. On `FOLD`'s `(7, 3)` layout the register and its exits are 12, the
far end 2 (two events, `(E0, _)` and `(E1, _)`), the first cell 4 and the
way back 3, for any system that is not a counter (`grill/recut-7x3.md`,
status and §1, §3), and `a t fd` has the same two far-end events (append `1`, append `0`)
and a front that reads the gate in both commands: 21, no halt. On
`T37PQ`'s and `G37`'s `(3, 7)` layout the 18 non-blank entries are
register, case flips, walk and gate, and the two appends take `(B, _)` and
`(C, _)`, as before. At `(2, 12)` the `(2, 13)`'s letters cost twelve
because its far end tells two arrivals apart (`12x2-2x12-design.md` §5),
which `a t fd` still does, and the `(2, 13)` appends Grill Tag's runs in
difference form (`0 (1 0)^k` becomes `0 1^(2k)`, `recut-2-symbols.md`
§8.5), where `a t fd`'s `1^k 0` is not a run; I did not try a table there.
No cell, and the system is unproved anyway.

## 5. What would move a cell, from the systems side [hand]

- **A proof for one of the 20-and-a-halt systems** at `(7, 3)`/`(3, 7)`
  (`N1`, `M0`, `N0`, `M1`, strict Grill Tag, `V37b`), or for `IPQ44`'s at
  `(4, 4)` or CQ at `(12, 2)`. Those tables already exist; the literature
  has no universality result for a cyclic tag variant with a blind or
  halting front case (the BIX page's proved list is Grill Tag alone).
- **A cheaper program source than ais523's register.** Every system here
  that fits a cell is driven by it, and its 10 to 12 entries at three
  symbols and 8 at two are the largest single item in every job count
  (`12x2-2x12-design.md` §4, `grill/recut-7x3.md` §1). Counters and clocks
  give fixed streams, not programmable ones; a rotating program word is a
  queue; `PQ54`'s integrate-then-difference register works only at
  `(5, 4)` (`register-transfer.md`: no other cell moves). At `(12, 2)`,
  `12x2-2x12-ideas.md` leaves open a register cheaper than its four states
  `U V W X`.
- **Rule 110 on finite rows** with a halting event a few entries can see
  (the three Rule 110 lanes).

## Log

- Start. Read `README.md` (universality), STATUS Track 2, `free-halt.md`,
  `t12a-trick.md`, `prior-art-2026.md`, `12x2-2x12-design.md`,
  `13x2.md` §1–6, `collatz-route.md`, `paradigms/README.md`,
  `no-shuttle.md`, `after-14x2.md` §3, `grill/recut-7x3.md` §0–1,
  `grill/recut-2-symbols.md` §8, `4x5.md` (the `U20` part),
  `baselines.md`. Gemini literature scan (job `gm-20261228-221240-3f10`).
- Already covered by earlier lanes, so priced here by reference: Collatz,
  FRACTRAN, Minsky machines and Post systems (`collatz-route.md`); binary
  tag (`binary-tag.md`); clockwise machines, iterated transducers, small
  CAs, lazy backgrounds (`no-shuttle.md`); reversible computation on the
  variant tables (`reversible.md`); 2-Echo Tag (`echo2.md`); the BIX
  neighbours of Grill Tag at two symbols (`grill/recut-2-symbols.md` §8);
  Rule 110 (the `rule110-*` notes and three running lanes).
- The framing of section 1 (P1/P2/P3) came first; every row of the table
  was then priced against it.
- `scripts/untried/bix_atfd.py` **[ran]**: `a t fd` = `T`/`Z`, 20,000 of
  20,000 agree; both two-command forms equal plain cyclic tag on their
  productions, 20,000 of 20,000.
- Smith's `(2, 3)` proof read for its finite initial conditions: the
  finite form is step-bounded, so its exit is no halt.
- Nothing fits, so nothing went to `main` by message.
