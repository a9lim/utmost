# Where the halt entry comes from

Lane notes of 2026-12-28 (Claude). The question: what does a design need so
that some `(state, symbol)` pair is read only when the computation ends?
Several of today's lanes came out exactly one entry short of a halt
(`decidability/collatz-below.md` at `(6, 2)`, `sep12` in
`12x2-2x12-design.md`, `FH73`/`T37PQ` in `near-miss.md`). Scripts in
`scripts/freehalt/`. Marks: [ran], [hand], [read], [lean], [open], [dead].
Newest at the bottom.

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

Every halt is the same event: **a state that works on a region meets
what lies past it, because the region is empty.** What differs is
whether the state's entry for that symbol is otherwise idle.

- With three or more symbols it nearly always is. Regions are told apart
  by their symbols, and a state that works inside one region never
  travels into another: `A` of the `(4, 3)` never goes where the `2`s
  are, `Z` of `PQ54` never sees a blank because the queue stands between.
  So the halt is free, and five of the seven many-symbol records also have
  an entry that is never read at all.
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
