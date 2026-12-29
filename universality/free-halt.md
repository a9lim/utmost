# Where the halt entry comes from

Lane notes of 2026-12-28 (Claude). The question: what does a design need so
that some `(state, symbol)` pair is read only when the computation ends?
Several of today's lanes came out exactly one entry short of a halt
(`decidability/collatz-below.md` at `(6, 2)`, `sep12` in
`12x2-2x12-design.md`, `FH73`/`T37PQ` in `near-miss.md`). Scripts in
`scripts/freehalt/`. Marks: [ran], [hand], [read], [lean], [open], [dead].
Newest at the bottom.

## Where it stands

- **The account** (sections 1, 2, 4): eight of the nine records halt when a
  state that works on a region meets what lies past it because the region
  is empty (the ninth, the `(2, 7)`, on a stray mark that event left).
  With three or more symbols that entry is idle by default (regions have
  their own symbols); with two it needs a *one-entry state*, one whose
  ordinary read is fixed by an invariant (a skip, a code invariant, a
  bounce, the blank frontier), and optimized two-symbol tables pack such
  jobs in pairs. A free halt on two symbols needs an odd one left over,
  on the end's path. Nine tricks named and priced (section 2), including
  the cheap-queue lane's `T12a` and Madison's borrowed entry.
- **The one-short tables** (section 3) [ran]: `M1` and twelve of the
  fifteen `(6, 2)` simulators have no one-entry job, `M2`/`M3` one packed
  pair each, `sep12` a packed `Z` and a blind `K`. Halving + tripling is
  12 in all fifteen (8 + 4 or 9 + 3). Their ends are 3 to 7 reads deep or
  invisible in the read sequence, so each is two or more states from a
  halt, not one.
- **No new table.** No halting `3x+1` machine at `(6, 2)`, no halt for
  `sep12` (superseded by `T12a`, whose halt costs the system), and the
  `(7, 3)`/`(3, 7)` application went to the t12a-trick lane. Two `(6, 2)`
  families priced by hand and found over budget (section 4); what is left
  open is listed there.

## Log

- Start. Read `collatz-below.md`, `collatz-7x2.md`, `collatz-unary.md`,
  `12x2-2x12-design.md`, `near-miss.md`.
- Scripts so far (`scripts/freehalt/`): `tr.py` (trace a standard string),
  `ctx.py` (for every state, each transition that enters it and the
  symbols read right after, over runs of `1^n`), `segctx.py` (the same per
  S-segment, and the contexts that only small values see), `sep12ctx.py`
  (the same for `sep12` on the bench of `ends/sep12.py`).

### 1. How the records get their halt [read, hand]

For each, the halt entry, what the state reads in ordinary use, the
invariant that the halting configuration breaks, and what the halt costs
beyond the jobs.

| record | halt | the state in ordinary use | invariant broken at the end | cost |
|---|---|---|---|---|
| Madison `(7, 2)` | `F0` | entered only from `B0`, the tripling extension, and reads the block's first cell, a `1`; `F1 = 1RG` skips it into the `G` sweep | the block is nonempty right of the extension. In `S(1)`, `B0` is reached right of the erased lone 1, and the next cell is blank | 0: `F` is the skip into `G`, which tripling needs anyway (`collatz-7x2.md`), and its 0-entry had no job |
| Madison `(4, 3)` | `A2` | `A` refills blanks leftward and erases the first one; a `1` always stands between the refill and the gap's `2` | the run of blanks `z` that holds `v - 2` is empty | 0: three symbols, and `A` never travels to where the `2`s are |
| Madison `(3, 4)` | `C3` | `C` fills the gap and turns onto a `2` | the run of twos (`v - 1`) is empty, so `C` turns onto the left-end `3` | 0, and `(B, 3)` is never read at all |
| Madison `(2, 7)` | `A5` | `A` never meets a `5`: every `5` is cleared by the bounce rule with `a >= 1` | `S(1)`'s first round runs that rule with `a = 0` and leaves a stray `5`; when the block later grows left, `A` steps on it | 0 (a stray symbol that already exists), and `(A, 6)` is never read |
| haskallcurry `(13, 2)` | `P0` | entered only from `J0` (a front `0` stays as the marker), reads the next cell | the code `(1\|01)*`: a `0` is always followed by a `1`. The empty queue is a blank after the marker | one state: `P1 = 1LL` only returns, which `J0` could have done itself |
| haskallcurry `(4, 5)` | `C0` | `C` reads register, gap and gate cells, never a blank | the left-end turn `A0 = 0RC` also fires on the right blank when the queue is empty, and `C` then reads a blank | 0, and a second way to reach `C0` (an append at an open gate with no data) is kept out by the compile (every append has three deletes after it) |
| haskallcurry `(2, 13)` | `(B, e)` | `B` reads letters after the marks | the word is nonempty; `e` is an end-mark symbol of its own | 0 |
| ais523 `(2, 14)` | `(1, _)` | state 1 dequeues at the first letter after the marks; only state 0 reaches the blank (appends) | the word is nonempty | 0, and `(1, e)`, `(1, q)` are never read |
| `PQ54` `(5, 4)` | `Z_` | `Z` crosses the `x` run and deletes the first bit | the queue is nonempty | 0 |

Eight of the nine halts are the same event: **a state that works on a
region meets what lies past it, because the region is empty.** The
`(2, 7)`'s is a stray mark left by that event earlier (trick 5). What differs is
whether the state's entry for that symbol is otherwise idle.

- With three or more symbols it nearly always is. Regions are told apart
  by their symbols, and a state that works inside one region never
  travels into another: `A` of the `(4, 3)` never goes where the `2`s
  are, `Z` of `PQ54` never sees a blank because the queue stands between.
  So the halt is free, and three of the seven many-symbol records
  (`(3, 4)`, `(2, 7)`, `(2, 14)`) also have an entry that is never read at
  all.
- With two symbols the regions share both symbols, so a state's reads are
  told apart only by local invariants. **A two-symbol halt `(X, s)` needs a
  state `X` that, in ordinary use, always reads `not s`**: a one-entry
  state. Both two-symbol records have exactly one, `F` and `P`; Madison's
  `F` exists for a skip that tripling needs, so its halt is free, and
  haskallcurry's `P` exists only for the halt, so it costs a state.

### 2. The tricks, priced [hand]

Entries counted the way the design notes count them: an entry is spent
when some ordinary run reads it.

1. **Region adjacency** (`(4, 3)`, `(3, 4)`, `(2, 13)`, `(2, 14)`,
   `PQ54`): the state that crosses or enters region `R` reads `R`'s first
   cell, and the boundary symbol of the next region only when `R` is
   empty. Free whenever that symbol is otherwise absent from the state's
   path, which is the default with three symbols and impossible with two.
2. **One-entry state** (two symbols): a state whose ordinary read is fixed
   by an invariant. Sources seen: a skip over a cell of known content
   (Madison's `F`), a code invariant read by a lookahead (`(13, 2)`'s `P`
   after a front `0`), a bounce return (the state that comes back onto the
   cell the previous one wrote), a step into cells that are always blank.
   Free when the state is there for its other job, one state when it is
   there only for the halt.
3. **Turn sharing** (`(4, 5)`): the event is routed through an entry that
   already has a job somewhere else (the turn at the left end), and the
   state after it tells the two places apart. Free beyond the detector's
   slot.
4. **Write before read** (`(13, 2)`'s `M0 = 1LF` at the push end): a write
   that the other job needs anyway puts a `1` where the lookahead will
   look, so an ordinary event that would otherwise look like the halting
   one (the push end looks like an empty pop) does not. Free when the
   write rides on an entry that is already there.
5. **Stray mark** (`(2, 7)`): the degenerate small case leaves a symbol
   where ordinary use keeps a blank, and a state that ordinarily reads only
   blanks there finds it later. With two symbols that state has to be a
   one-entry state on `0`, so this is trick 2 with a delay.
6. **Discipline** (`(4, 5)`'s second halt; on the `3x+1` side the slack
   "halt on any value `<= K`" of `collatz-below.md`): let the halt entry
   also be reached by some non-final event, and make sure the inputs that
   matter never produce it. Free in entries; the price is in the compile
   (or, for `3x+1`, nothing: every value `<= K` reaches 1).
7. **Packing**, which works against all of these: an optimized two-symbol
   table puts two one-entry jobs that read opposite symbols into one state.
   `sep12`'s `Z` is two of them (`U0 -> Z` always reads `0`, the push-exit
   fix; `D0 -> Z` always reads `1`, the pop step). `M2`'s `E` is two (`C0 ->
   E` always reads the `1` that `A0` wrote two steps before, a breadcrumb
   that exists so that `E` can be shared; `D1 -> E` always reads `0`), and
   so is `M3`'s `D`. A packed state has no idle entry, so **a free halt
   needs an odd number of one-entry jobs, with the halt's detector the one
   left unpaired.**
8. **Borrowed entry** (Madison's `(7, 2)`, seen with `ctx.py` [ran]): the
   halting configuration does not need its own entry at the point where it
   first differs. In her table `B` is entered from `A1` (the kept cell,
   always a `1`: 2,532 reads for `n = 2..40`, and a `0` only 37 times, once
   a run, at `S(1)`) and from `E1` (the tripling extension, `0` or `1`).
   At `S(1)` the `A1 -> B` context reads `0` and so runs the extension's
   entry `B0` in the wrong place; `F`, which `B0` always enters and which
   ordinarily reads the block's first `1`, finds a blank. So the halt sits
   one step after the divergence, in the first one-entry state on the path
   of the borrowed job.
9. **A repair that does the lookahead** (the cheap-queue lane's `T12a`,
   `cheap-queue.md` §2, in main): the queue in `(1 | 1 0)*` makes the front
   cell non-blank unless the queue is empty, so the pop's front state `J`
   is a one-entry state (`J1`) and `J0` is the halt; and the return walk's
   double-zero repair (`F1 = 1LL`) also finishes the pop, so the
   `(13, 2)`'s lookahead `P` goes away. Twelve states, 23 instructions and
   the halt. The price fell on the system: with two symbols the two parity
   paths of the push differ by one inserted cell, which changes either the
   letter count or the `c` parity and never both, so the queue it runs
   (CQ) integrates and looks like a fair coin. That lane's note has the
   argument; it is the clearest case of a free halt bought by changing what
   is computed.

### 3. The one-short tables, by this account [ran]

`ctx.py` on the fifteen `(6, 2)` simulators (`n = 2..40`, their own
conventions) and `sep12ctx.py` on `sep12` (300 instances of `sep12.py`'s
bench):

- **No one-entry job at all** in `M1` and the twelve `OFFSET +1`
  simulators: every state has some entering transition after which it
  reads both symbols.
- **One packed state** in `M2` (`E`: from `C0` it always reads the `1`
  that `A0` wrote two steps earlier, from `D1` always a `0`) and in `M3`
  (`D`: from `C0` always `1`, from `E1` always `0`). Two one-entry jobs
  each, paired, so nothing idle.
- **Halving plus tripling is twelve every time** (`cores.py`: entries read
  on even segments `S(2k) -> S(k)`, `k >= 2`, against those read only on
  odd ones): 8 + 4 in thirteen tables, 9 + 3 in `M2` and `M3`. A richer
  halving core makes tripling cheaper by exactly what it costs.
- **No borrowed route at depth one**: the segments from values 1 and 2 of
  `M1`, `M2`, `M3` produce no (state, entering transition, symbol) triple
  that the segments from values 3 to 199 do not (`segctx.py`). So even a
  seventh state splitting one transition would not isolate the end in one
  step for these three; Madison's table does it because `A1 -> B` is
  one-entry in ordinary use.
- **`sep12`**: `Z` is packed (`U0 -> Z` reads `0`, `D0 -> Z` reads `1`),
  `K` is blind (`K0 = K1 = 1LL`, its read is irrelevant), and every other
  state branches. The push end reaches `K0` exactly as the empty pop does
  (`12x2-2x12-design.md` §4). Superseded for `(12, 2)` by `T12a` above.

So none of the one-short tables has an odd one-entry job, which is what a
free halt needs on two symbols, and the simulators show why it is hard to
get one at `(6, 2)`: every state of the halving round is a genuine branch
(walk over ones and stop, or alternate for parity), and tripling's extra
entries are spent on a state that branches too.
- **How far each simulator's end is from ordinary use** (`depth.py`): the
  shortest window of consecutive reads `(state, symbol)` in the segment from
  value 1 or 2 that no segment from values 3 to 119 contains. A halt that
  leaves the ordinary moves alone has to see at least that much history
  (one split state per step of it, roughly), so this is a lower bound on
  the extra states a halt costs these tables:

  | table | value 1 | value 2 |
  |---|---|---|
  | `M1` | 7 (the cycler's period `F1 D0 A1 B0 C0 F1 D0`) | never |
  | `M2`, `M3` | never | never |
  | `OFFSET +1`: `1RF0LB…`, `1RD0LB…` | 3 (`C0 C1 D0`) | 6 |
  | `OFFSET +1`: the four `0LB1RA…`/`0RB1LA…` | 5 | never |
  | `OFFSET +1`: `1LA1LB…` (two) | never | 7 |
  | blank `OFFSET +1`: `0RB0LE…` (two) | 5 | never |
  | blank `OFFSET +1`: `1RB1RF…` (two) | never | 7 |

  "Never" means the whole small-value segment (up to 400 reads) is, read
  for read, a piece of some large-value segment: the end is invisible in
  the read sequence and a detector would have to read cells the machine
  does not. Madison's `(7, 2)` is at depth 1 (with her halt replaced
  by a dummy, `F` never reads a `0` on values >= 2, so the read `F0` alone
  is new; the borrowed `A1 B0` is the step before it), with the detector
  already in place. So the fifteen are
  not one state from a halt, they are three or more, which matches the
  count: nothing in them is idle, and their ends are not local.

### 4. What a design needs, and where the one-short tables stand [hand]

**The answer to the question.** A `(state, symbol)` pair is read only at
the end when (a) some state's ordinary reads of that symbol are excluded
by an invariant, and (b) the end breaks the invariant at that state, and
(c) no ordinary event breaks it too. With three or more symbols (a) is the
default, because a state working in one region never meets the next
region's symbols, so the work is in (b): a region that becomes empty, as in
eight of the nine records (the `(2, 7)`'s stray mark is the other). With two symbols (a) is the whole difficulty:
it needs a one-entry state, and optimized tables have none spare, because
they pack one-entry jobs in pairs (trick 7). Condition (c) is where `sep12`
and the `(4, 5)` differ: `sep12`'s push end is an impostor of the empty pop
that no single split removes (the two share `D0 Z1 K0` and differ only
left of `D`, so a split would need three states), the `(13, 2)` removes its
impostor by writing first (trick 4), and the `(4, 5)` keeps its impostor
and compiles around it (trick 6).

**What the halt costs, by the depth of the end.** Zero when a one-entry
state is already on the end's path (Madison's `F`, `T12a`'s `J`, and every
many-symbol record); one state when the end differs from ordinary use in
the cell that one transition lands on (a split, the `(13, 2)`'s `P`); a
split per step beyond that. The fifteen `(6, 2)` simulators are at depth 3
or more, or never (section 3), so their distance to a halt is two states or
more, not one.

**`(6, 2)`, `3x+1`.** A halting table there is an exact simulator in 11
entries plus a one-entry detector, or 12 entries with a free detector,
which is the same thing. Every simulator known uses 12 (halving + tripling
= 8 + 4 or 9 + 3, never less), the S-chain searches of `collatz-below.md`
leave no halting table in the covered space, and I see no ingredient in
the records that saves the entry: Madison's free halt rides on a skip
state (`F`) whose existence is the price of her two-sweep tripling, so her
table spends 13 on simulation to get the halt for free, where `M1` spends
12 and has none. Two families I priced by hand and did not run:

- *A dedicated round-start state* (`A1` only, `A0` the halt, with the value
  stored as `1^(v-1)` so that value 1 is the empty block and the start's
  first read is the test, which is `T12a`'s pattern). The return then has
  to land exactly on the block's first cell. Madison's halving gets its
  parity for one entry by merging the round start with the refill
  (`A0 = 1LE`, `A1 = 0RB`); unmerged, the refill needs both its states
  plus a bounce back onto the first cell, and halving alone comes to about
  12 entries before tripling. Over budget by the count. A seeded run of
  `schain.c` (`A0` fixed as the halt) takes 80 s at five states (227 M
  nodes, nothing) and would take about four CPU-hours per convention at
  six [ran at five; six not run, jobe full tonight].
- *Tripling at the right frontier*: the cells past the right block are
  always blank, so a state that writes there is a natural one-entry state
  on `0`. But the walk over the right block that reaches the frontier has
  to carry the mode (halving writes nothing there), which costs two
  two-way walker states, more than the entry it frees.

Not covered and left open: six-state halving cores of 9 or 10 entries in
the conventions other than `1^v` with the head on the block (where twelve
of the fifteen simulators live); the 8 + 4 / 9 + 3 pattern says a core of
9 would need a tripling increment of 2 to leave room, which no table has
shown. Non-unary encodings and rest forms with persistent marks are open
too, and I have no candidate in them.
