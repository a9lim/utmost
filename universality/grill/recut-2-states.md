# Recut at two states: below `(2, 14)`

Started 2026-12-25. Goal: a two-state machine with thirteen symbols or fewer
on the architecture of ais523's `(2, 14)`, using (1) no padding in the
machine and (2) skip tag (a 1 on the tape stands for `1 0`).
Code: `../scripts/grill/recut-2/`. Marks: **[ran]**, **[hand]**, **[open]**.

**Status (kept current):** **no machine below fourteen symbols.** Lowest
count that passes the bench: 14 (`D1`, skip tag on the `(2, 14)`, tested).
Closest below: `D6`, thirteen symbols, simulates correctly up to two corner
cases and has **no reachable halt**: it uses all 25 entries a two-state
register leaves live and needs a 26th. Summary in the last section.

## Log

### Bench [ran]

`../scripts/grill/recut-2/bench.py`: the `(2, 14)` as printed (wiki example
7,959 steps, 19 dequeues), the same table as a `Design` of the shared harness
(7,959 steps, 26 entries), and `G38` on five cases through its own `check`.
`d2.py` holds the designs; `skip_check` compares a machine with Grill Tag
through `g38.expected` (unread word `= mu(Q) ++ [0]` at every dequeue).

### What in the `(2, 14)` is only for padding [hand]

Real command stream of the `(2, 14)`: every state-0 exit of the register is
followed by a spurious state-1 visit. Run `n` is `1^(2n+1) 0 [1] 1^j 0 [1]`
(`[1]` spurious). The last `[1]` is the dequeue of the next run. Forms:
idle (marks `>…>`, word `iI`), open (marks `>…>`, word `xX`, `o`),
blocked (`>…><`), double-blocked (`>…><<`).
- Double-blocked exists because the `0` that stops an extension would
  unblock a run that read a 0; the `1^j 0` tail then needs a second
  unblock. It costs **no symbol and no entry of its own**: it is `(1, i) ->
  < L 1` followed by `(1, <) -> < L 0`, and `(1, <)` is also "command 1 on
  blocked" and the return of the stop.
- So dropping padding alone frees nothing in the `(2, 14)` table. What it
  frees is the *requirement* that a form ignore 1-commands for a whole
  tail, which lets skip tag reuse "blocked" as "skip the next run".

### D1: skip tag on the `(2, 14)`, 14 symbols, 26 entries [ran]

Three changes to the printed table: no inversion (`x -> a`, `X -> A`);
`(0, o) -> i L 1` (the stop turns the `o` into the final 0, so the grill
`0 1^n` is written as `1^n 0`, ones inserted before the `o`); `(1, i) -> <
L 0` (a read 0 gives blocked, not double-blocked). Run `n` is `1^n 0`
(weight `n + 1`, as in `SpacedGrillWitness`). After a stop the mark is
blocked, the spurious 1 and the next run's ones are ignored, its 0
unblocks and the spurious 1 after it dequeues: that is the skip.
Small cases: 12 agree with `g38.expected` (one skipped for weight).
Spec `---7RB2LB2RA2LB2RB4LA5LA6RA7RA---dRBbRA---_1LB4LA3LB2RB6RB7RB8LB9LB6RB7RBaRAcLBbLBcRA`.
Still 14 symbols: `e p P q`, `> <`, `i I`, `x X`, `a A`, `_ o`.

### Where D1's 20 word-side entries go, and the budget [hand]

`(2, 13)` has 26 entries. The register takes 6 on 4 symbols and wastes
`(1, e)`, `(1, q)`. So the word side has 9 symbols and 18 entries, and D1's
word side is 10 symbols and 20 entries: **one symbol and its two entries have
to go** (or the register's two dead entries be put to work).

| job in D1 | entries |
|---|---|
| marks: pass right in 0 and in 1, return/unblock, ignore/stop-return | 4 on `> <` |
| idle letters: D-cross (0), dequeue (1) | 4 on `i I` |
| open letters: stop-cross (0), append-cross (1) | 4 on `x X` |
| transit letters: return to open (0), return to idle (1) | 4 on `a A` |
| ends: put `o`, halt, `o -> 1` + new `o`, `o -> 0` | 4 on `_ o` |

Redundancy seen: `(0, x/X)` (stop-cross) does the same as `(0, i/I)`
(D-cross); the stop crosses only to turn `o` into `i` and `xX` back to `iI`.

**Dead ends reasoned through so far [hand]:**
- *One crossing type only* (stop done at the gate, D and append both cross in
  state 0): the far end then sees a uniform operation `E` per trip, `E^(n+1)`
  per read 1, and no finite-state `E` on the tail gives `1^n` plus one `0`
  with `n >= 0` (tried: `o` placeholder, "last 0 -> 1 then 0", toggles; each
  gives all-ones, one alternating string, or counters that never multiply).
  So two distinguishable crossings are needed, as in `recut-3-states.md` §2.
- *Two letter pairs only* (rest `F1`, transit `F2`): four slots
  `(state, pair)`; needed are dequeue, two crossings in different states, a
  return on a pair other than its own state's crossing. Both crossings then
  sit on the rest pair and the dequeue slot is "state `1 - r` on a
  transit-form cell", i.e. the head cell must be *armed* (kept in transit
  form). Nothing arms it: a right-mover that converts the head lands on the
  second cell as a crosser; the return converts every cell back. [open:
  arming through the marks or the register's bounce on `q`.]

### Hand analysis after D1: which symbol can go [hand, nothing run]

Facts established, each a few lines of case analysis:
- **The marks are already minimal.** Garbage as word letters (as in `G38`)
  still needs a boundary symbol with a passed form and a blocked form: the
  same two symbols and four entries as `> <`.
- **`e` can be the blank** only if state 0 never reaches the right-hand
  blank: `(0, _)` becomes the register's turn. Then every far-end action
  goes through `(1, _)` and `o`, and the two returns (to open letters, to
  idle letters) can no longer be told apart by state. Not pursued further.
- **Dropping `o`** (far end `(1, _) -> A L 0` append 1, `(0, _) -> a L s`
  append 0): 13 symbols, but (i) the halt loses its entry (all 24 live
  entries busy, `(1, e)` and `(1, q)` unreachable), and (ii) the dequeue of a
  1 crosses in state 0 like the stop, so both do the same thing at the blank
  and come home in the same state: one of them is wrong. `o` is what lets D
  mark "open" without appending.
- **Stop as a bounce** `(0, x) -> i L 1` (arm the head cell, no crossing)
  frees the stop's crossing but then only state 1 ever crosses open letters:
  one append type, dead language.
- **Zig-zag crossing**: with `(1, a) -> a R 0` a state-0 head *can* cross
  open letters two steps forward one back (`x -> i` L1, bounce on the
  transit cell behind, `i -> a` R0). It needs the cell behind to be a
  transit letter, so it does not start at a mark. Not used yet.
- **Alternating forms (raw Grill Tag, no `mu`)**: budget fits. Letters `U`
  (unread: state 1 reads, state 0 crosses and appends 0, return-0 gives `V`)
  and `V` (state 1 crosses and appends 1, return-1 gives `U`); `(0, V)` is
  free for the halt. 13 symbols `e p P q > < i I x X a A _`, 22 entries
  + 2 free + 2 dead. A register `0` with its spurious `1` appends `0 1` and
  comes back to `U`: `(0 1)^n` is `n` zeros of program. Open: the final `0`
  of the grill `(0 1)^n 0`, and the closed form (after reading a 0 the run's
  zeros and their spurious ones must do nothing, a real 1 must dequeue):
  a return in state 1 through `(1, <)` either always blocks or never does.

### More hand analysis: the armed-head family and why it is one entry short [hand]

- **`(1, q)` is usable.** A 0-trip that comes home in state 1 lands on the
  `q`; `(1, q) -> p L 0` would start the next sweep with no spurious 1.
  Also a `q` (or `e`) written on the word side can be given a state-1 job.
  `(1, e)` stays dead unless an `e` is written on the word side.
- **Armed head (D6, not yet run).** Word at rest in `xX` (state 1 crosses);
  only the head cell is turned to `iI` ("armed") before it is read.
  `(0, x/X) -> i/I L 1` arms; a mark behind sends the head home (`(1, <) ->
  < L 0`, which also blocks), a transit letter behind sends it on
  (`(1, a) -> a R 0`, then `(0, i) -> a R 0`): the same entry is "arm" and
  one step of a zig-zag state-0 crossing. No `o`, no return in state 1, no
  conversion trip. Forms: O (unarmed, unblocked: 1 appends, 0 arms and
  blocks), K (armed, blocked: 1 ignored, 0 unblocks, spurious 1 reads).
  Read 0: consume, arm the next cell, block. Read 1: has to append the `0`
  of `0 1^n` (unlagged, tape `mu(Q)`), by a zig-zag crossing that starts on a
  reflector: the consumed cell written as `q`, `(1, q) -> < R 0`.
  13 symbols `e p P q > < i I x X a A _`, and it uses all 25 live entries:
  marks 4, letters 12, blank 2 (append 1, append 0), `(1, q)`, register 6.
  **Nothing is left for the halt**, and two corner cases are wrong: a read 0
  with no next cell arrives at `(0, _)` like the append, and a read 1 that is
  the last cell puts state 0 on the `q`.
- **The same count from the other side.** Merging `e` into the blank and
  keeping `o` (all 26 entries live, `(0, _)` the register's turn) gives 21
  jobs for 20 entries. Without zig-zag (D1's three forms) the dequeue of a 1
  and the stop both arrive at the far end in state 0 and need `o` to differ.
- **Far end needs three arrivals** (append 1, append 0 or a turn, halt) and
  the blank offers two. A third is `o` (a symbol), or a tail-value branch
  `(1, _) -> Y L 1` then `(1, a)`/`(1, A)`: that one cannot make a delimiter
  (checked for set, invert, scan: each merges unary groups).
- Other things tried by hand and dropped: stop consumes the gate cell; a
  leftover 0 in place of the read 1 (the machine then advances three runs
  on a 1, and no block code fixes 3:1 against 2:1); register symbols as a
  three-state gate cell `q -> P -> p` (old gates are not transparent); `e`
  as a filter mark; reads by state 0 with inverting crossings in state 1
  only (two letter pairs, 12 symbols, but one arrival type at the far end
  and no way to make the odd-length grill).

### D6 on the bench: thirteen symbols, right up to the corners, no halt [ran]

`d2.py` (`D6`), symbols `_ < > i I a A x X e p P q`. First run broke: the
far end wrote the new cell in transit form and stepped left, so it was never
turned to rest form; fixed by writing `x`/`X` directly (`(1, _) -> X L 0`,
`(0, _) -> x L 0`). Then 9 small cases and 206 random systems agree with
`mu(Q)` at every read (15,596 reads), the comparison stopping before the
first corner. Table (state A is the answer's state 1):
`8LB1LB1RA1RBcRB5RB6RB5RA6RA---cRBaRA1RB_7LB2LB1RB5RB6RB7LB8LB3LA4LA9RAbLBaLBbRA`
`utmost parse` reports `states=2 symbols=13 active_instructions=25
has_halt=true`, but the `---` is `(1, e)`, which nothing reaches: **D6 never
halts and is not a machine for the cell.** The corners, run directly:
- `[0]` on `0` (Grill Tag halts after one step): D6 reads `(0,)` for ever.
  The read 0 steps right to arm the next cell, finds the blank in state 0
  and appends a 0 there, as the zig-zag of a read 1 does.
- `[1]` on `10` (tape `1`, the read 1 is the last cell): the next read shows
  `(0, 1, 0)` where `mu(Q)` is `(0, 1)`. State 0 comes back onto the `q`.

### Test [ran]

`../scripts/grill/recut-2/test.py`, 5 s. `D1` (14 symbols, `utmost parse`:
2 states, 14 symbols, 25 instructions, halt): 13 edge cases (empty word,
weight 1 to 16); 300 random systems with any word (encoder runs `len(word)`
Grill Tag steps): 181 halt, 119 run on, 11,575 dequeues; 300 with spaced
words encoded as they are: 167 halt, 133 run on, 13,497 dequeues; weights
1 to 32. Halting agrees and the queue is `mu(Q) ++ [0]` at every dequeue.
Covers: weight `2^m`, every spaced word directly. One run of free length is
what it needs from the bridge (each unit of length is one command).

### Account: why thirteen was not reached [hand, with D1 and D6 run]

Entry budget at `(2, 13)`: 26. The two-state register takes 6 and leaves
`(1, e)` dead; `(1, q)` can be given a job. So 19 entries for the word side,
halt included. What each design needs there:

| job | D1 (14 symbols) | D6 (13 symbols) |
|---|---|---|
| marks: pass in 0, pass in 1, return, block | 4 | 4 |
| read the head (state 1 on `iI`) | 2 | 2 |
| crossing in state 1 (append 1) | 2 | 2 |
| crossing in state 0 | 2 (plain, the stop) | 4 (zig-zag: 2 + 2 bounces) |
| arm the head / make the word readable | 2 + 2 (D-cross, return to `iI`) | 2 |
| return | 2 | 2 |
| far end | 4 on `_ o` (put `o`, `o -> 1`, `o -> 0`, halt) | 2 on `_` (append 1, append 0) |
| reflector for the read 1 | | 1, `(1, q)` |
| halt | in the far end | none |
| total | 20 | 19 without a halt |

The jobs that would not share:
1. **Two crossings in different states and a read** need three slots on the
   resting letters, and a pair has two. D1 pays a second resting pair and a
   conversion trip; D6 pays the zig-zag. (Two pairs only would mean arming
   by a right-mover, which always runs on as a crosser.)
2. **The far end needs three arrivals** (two appends, or an append and a
   turn; and the halt) where the blank has two entries. D1 buys the third
   with `o`. In D6 the halt has to share `(0, _)` with the append of a 0:
   both are "state 0 steps onto the blank", and what tells them apart (the
   cell behind) is seen only after the write.
3. **The block and the arming bounce are one entry** `(1, <) -> < L 0`,
   so "arm without blocking" is not available; that is what rules out the
   cheaper variants (leftover 0 in place of the read 1, which would free
   `(1, q)` for the halt and fix the second corner, but then a 1 costs three
   runs and a 0 one).

### Left for whoever picks this up [open]

- D6 plus one entry is a machine. Places to look for it: the block
  (job 3), a far end that branches on the cell behind before writing, or a
  register without the dead `(1, e)` (a left end shared with a word symbol
  whose state-0 entry is `S R 1`; none of D6's is).
- A language change: let a read 1 *modify the next cell* instead of
  appending the delimiter (then only one append type is needed, the zig-zag
  and `(1, q)` go, and there is room for the halt). Whether "read 1: zero
  the next cell, append `1^n`" is universal by some compile is not known to
  me; it is not Grill Tag under `mu`.
- The register symbols as a gate: a cell left of the head cycling
  `q -> P -> p -> q` under passes costs no entries. Old gates are not
  transparent, which is where I stopped.
- `(1, q) -> p L 0` (a 0-trip that returns in state 1 starts the next sweep
  with no spurious 1) is unused by every design above.

### The `(8, 3)` lane's devices, read against two states [hand, nothing run]

The coordinator pointed at `recut-few-symbols.md` §4, §5, §7 (`INV`). Read
once; none of the four removes the missing entry.

1. **One tape cell per Grill Tag cell, late 0, current cell as its own gate,
   run `0^n 1`** (command 0 appends the pair `1 0` on an open cell, command
   1 moves on and appends one 0 after a 1). It fits the register's quirk
   well: a 0 and its spurious 1 are two trips, one per cell of the pair,
   and the weight is `n + 1`. Two things stop it here.
   - `INV` finds the current cell by position: a state of its own stands on
     the cell after the separator. With both states carrying the command,
     the current cell has to differ from the unread cells by its letters,
     so every move has to **arm the next cell**: read a resting letter. Both
     states already cross resting letters. That is the arming problem of
     D6 again (state 0 arms, and then crosses only by zig-zag).
   - The spurious 1 and a real 1 arrive alike at the current cell. Telling
     them apart is a temporary mark (two symbols), or cancelling the
     spurious 1 with `(1, q) -> p L 0`, which needs 0-trips home in state 1
     and 1-trips in state 0: two returns, marks passed left in both states,
     both blank entries (`(0, _)` first cell of the pair, `(1, _)` second
     cell and the late 0, which then want different return states). Count:
     register 6, `(1, q)`, marks 4, current cell 4, crossings 4, returns 4,
     blank 2 = 25 of 25 live entries, with no arming and no halt.
   - Run through D6's three forms instead, a pair takes three 0-commands
     and ends on the move entry. No assignment found.
2. **Reversed layout.** The command has to be carried back across the
   register. The two-state register's right sweep uses the state as the
   running XOR (and `q` as its zig-zag); nothing is left to carry with.
3. **Polarity so that an exit entry is also the first cell of a pair.** There
   is no exit entry here that writes: the marks pass the command through
   and the far end is the blank's two entries. Not applicable.
4. **Halt from a move that finds no next cell.** That is D6's first corner:
   the arming step is state 0 stepping onto the blank, which is the far
   end's state-0 append (a `0` in D6, the pair's first cell under device 1).
   Same collision either way.
