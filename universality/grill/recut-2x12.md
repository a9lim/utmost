# Recut at two states, twelve symbols

Started 2026-12-26. Goal: a standard universal machine with 2 states and 12
symbols (explicit halt, finite support, blank on both sides), or the exact
entry count where the attempt stops. Code: `../scripts/grill/recut-2x12/`.
Marks: **[ran]**, **[hand]**, **[open]**.

**Status (kept current, last update late in the session):** no `(2, 12)` table.
Bench runs on the `(2, 13)`; three probes run (`probes.py`). Every family
counted lands at 26 jobs for 24 entries, i.e. one symbol short, not one
entry. See "Where it stops" at the end.

## Starting point

- `(2, 13)` (`../2x13.md`): ais523's `(2, 14)` with the blank as the register's
  `q`. 26 of 26 entries.
- `recut-2-states.md`: `D1` (14, skip tag), `D6` (13, armed head, no halt).
- `../after-2x13.md` section 4: the device to try first. Blank is `q`, no
  far-end mark. State 1 on the far blank reads `(1, q)` (free). State 0 on the
  far blank is forced through `(0, q) = P R 1`, then `(1, q)` on the next
  blank; if that goes left in state 0, the `P` is lowered to `p` on the way
  back. One free entry, two appends: `Y` and `p Y`.

## Log

### Bench [ran]

`../scripts/grill/recut-2x12/bench.py`, self-contained (tape grows on both
sides, since the blank is `q` and the left end creeps). The `(2, 13)` table
of `../2x13.md` as rules gives the same spec string; `PPppPpPPpP>Ie` halts
after 2,488 transitions; 300 random systems against the Grill Tag reference:
187 halt, 113 run on, 18,348 dequeues compared, all 26 entries used (26 s).
Register cells from `reg_cells(cmds)`: left end `P P`, a command stored
inverted, a state-0 exit followed by a spurious state-1 exit.

### Fixed facts about register symbols standing in the word [hand]

With the blank as `q` and the five register entries fixed:
- state 0 on `p`/`P`, from either side: toggles it and goes **left** in
  state 0. So state 0 never crosses a register cell rightwards; a `p`/`P` in
  the word is a wall for a right-going state 0 and a free pass (with a
  toggle) for a left-going state 0.
- state 1 on `P`: writes `p`, right, state 1 (a pass).
- state 1 on `p`: writes `q`, right, state 0. If the next cell `Z` has
  `(0, Z) = Z' L 0`, the head comes back on the `q`, pays `P`, and goes on
  in state 1 over `Z'`: net `p -> P`, `Z -> Z'` then `(1, Z')`.
- `(0, q) = P R 1` anywhere a `q` stands.
- `(1, q)` is the one free register entry.

### The device, read closely [hand, nothing run yet]

`(1, q) = Y L 0`: a state-1 arrival on the far blank appends `Y`; a state-0
arrival appends `p Y` (the `P` is lowered by the return). Consequences worked
out by hand, each a dead end or a constraint:

1. **A register cell in the word is a wall for state 0.** So in any design
   that keeps `p`/`P` in the queue, every crossing is in state 1 and every
   return in state 0. The trip then carries no information to the far end:
   what is appended is decided by the far end's own form (last cells), a
   fixed automaton. Tried by hand: an end form `o` with `(1, o) = a R 0`
   (every arrival a pair), `(0, o)` as a second action after a zig
   (single/pair strictly alternate: grills with `n = 1` only). No variety.
2. **The junk `p` can be turned into a letter** only one way: a state-1
   crossing hits it, `(1, p) = q R 0`, the next cell `c` has
   `(0, c) = c' L 1`, and `(1, q) = Y L 0` writes `Y` where the `p` was. So
   "state-0 arrival, then one state-1 crossing" gives `Y Y'` with no register
   cell left, and the state-1 crossing is absorbed. That fits the register's
   quirk (a 0-command and its spurious 1 make one pair). Raw coding then
   wants `Y` = the 0 letter (it is also the single) and `Y'` = the 1 letter:
   grill `(0 1)^n 0`. **Conflict:** `(0, Y)` is also what a state-0 crossing
   does to every resting 0 cell it steps on, so a state-0 crossing turns 0s
   into 1s. A fresh letter `y` for the appended 0 does not help: the
   conversion rewrites `y`, and the next pair's state-0 crossing meets it
   before any state-1 crossing has normalised it.
3. **`(1, q) = S L 1`** (the other variant): single `Z`, pair `Z S''` in one
   trip with `(0, S) = Z L 0`, `(1, S) = S' L 1`, `(0, S') = S'' L 1` and a
   bounce on the last transit letter. No register cell left, but it costs
   both entries of the twelfth symbol, and the pair is again "the single
   plus an extra cell".
4. **In mu coding** (one cell for `1 0`) the grill is `0 1^n`: a delimiter
   and `n` fillers, all single cells of two kinds. The device gives one kind
   of single and that single with an extra, so the delimiter always comes
   with a filler glued on (`n + 1` fillers), or the first filler-crossing is
   absorbed and the order is wrong (`F D F^(n-1)`), and `n = 0` breaks.
5. **Several register cells in the queue form a second prefix-XOR register.**
   With `b_i = 1` for flavor `p`, a state-1 crossing and its return map
   `b -> prefixXOR(b)`, and the head reaches the far end in state 0 iff the
   parity of `b` is odd. Fixed points: all `P`, and all `P` but the last.
   A 0-command flips `b_1` (the first register cell it meets), which after
   the next crossing flips every cell. No way found to steer it.
6. **A single tail flag** (one register cell, then cells `W`, then a
   placeholder `Y`): a 0-command that crosses the letters before it flips
   it; a 1-command reaches `Y` in state 0 (flag `p`, after a zig) or in
   state 1 (flag `P`). Two far-end actions chosen by the commands, for free.
   What breaks it: the flag has to be taken out again before the next grill
   (two flags and item 5 applies), and item 2's conversion needs the cell
   right after the flag to send state 0 back in state 1, while state 0 has
   to cross letters to reach the flag at all.

### F: a placeholder and no device [hand]

Both states cross resting letters directly (`(s, x) = a R s`,
`(s, X) = A R s`), return in state 0 (`(0, a) = x L 0`, `(0, A) = X L 0`),
far end `(1, o) = a R 1`, `(1, q) = o L 0`, `(0, o) = X L 0`. A lone
1-command turns the placeholder into an `x` and writes a new one; a
0-command turns it into an `X`, and its spurious 1 writes the new
placeholder. So `I -> x`, `Z -> X`: both appends, no register cell in the
word, 14 entries with the register, `(1, a)` and `(1, A)` free, four symbols
left. **What it lacks is a way to read the head:** all four entries on
resting letters are crossings, so nothing can arm or read a cell that both
states cross (D6 armed with `(0, x)`, D1 with a second resting pair; either
brings the count back to 24 with no halt).

### More hand analysis: where every family lands [hand]

Counts are entries out of 24; the register takes 5 and `(1, q)` is in the
far end's count.

- **Why F cannot read at all.** If both states cross a resting letter, a trip
  that steps on the first queue cell cannot stop before the far end, and the
  sweep back treats every cell alike. So no entry ever singles out the head.
  Reading needs an entry on a resting letter that is not a crossing (D6's
  arm, with the zig-zag that it forces) or a second resting pair (D1's idle
  letters). Either way letters cost 12.
- **F with a gate cell** (garbage kept as resting letters, a gate `S`/`T`
  with one transit form, in the manner of `(3, 8)`): 20 to 22 entries before
  the dequeue, and the dequeue (move the gate one cell, set it by the cell it
  passes) is not possible for the reason above. The `(3, 8)` does it with a
  left-going state landing on a resting cell; with two states that entry is
  a crossing.
- **D6 letters, blank as `q`, far end with a placeholder** (`(1, o)` filler,
  `(0, o)` delimiter, `(1, q)` new placeholder): 5 + 4 + 12 + 3 = 24 with no
  reflector and no halt. A reflector for free: read a 1 by writing the head
  as transit `a` and stepping right in state 0; the zig-zag bounce on `a` is
  already in the table. The return then restores the cell as a resting 0, a
  phantom cell that is read again later. A 1 then costs three runs and a 0
  one, where Grill Tag spends two and one; fixing the timing needs a third
  mark symbol.
- **D1 letters, blank as `q`, far end with a placeholder**: 5 + 4 + 12 + 3 =
  24, no halt, and "put the placeholder" after reading a 1 is a state-0
  arrival on the blank, i.e. the device's junk `p`, which then blocks the
  stop (state 0 has to cross it) and the return in state 1.
- **The device with register cells kept in the queue runs away.** If a
  resting letter lets state 0 pass rightwards, a zig at the last register
  cell reaches the blank in state 0, appends `p Y`, pays the `q` on the way
  back and re-enters in state 1, which zigs at the new `p`: one more pair,
  for ever. If the letter bounces state 0 instead, state 0 never reaches the
  blank and there is no pair. [to run as a probe]
- **Marks as register cells** (`>` as `P`, `<` as `p`: two of the four mark
  entries are the register's) makes the mark row a part of the register:
  each mark XOR-accumulates the command stream.
- **Any design in which all 24 entries are instructions cannot halt**, even
  after the word is empty, so a table needs 23 working entries. Every family
  above is at 24 or more before the halt.

### A resource not used before: the register branches on the return state [hand]

Every design so far returns to the register in state 0. The five register
entries also answer a return in state 1, for free. With `L` the register's
last cell while the head is out: after a 1-exit `L = p`, after a 0-exit
`L = q`, during the spurious 1-trip `L = P`.

- return in state 0 on `p` or `P`: the normal sweep (next command);
- return in state 0 on `q`: `P R 1`, the spurious 1-trip;
- return in state 1 on `p`: `(1, p) = q R 0`, an immediate **0-trip**;
- return in state 1 on `P`: `(1, P) = p R 1`, an immediate **1-trip**;
- return in state 1 on `q`: `(1, q)`, the far end's entry, so a 0-trip must
  come home in state 0.

So `L` cycles `p -> q -> P -> p` with trips `T1@p, T0@q, T1@P, ...` for as
long as the word answers 1 (at `p`, `P`); a 0 at `p` or `P` leaves the loop.
Leaving at the place the command did not enter by (1-command leaving at `P`,
0-command leaving at `p`) toggles `L` against the plan, which complements
every later command. A conditional 0-trip costs no entries.

Dead ends with it so far (hand): (a) state 1 reads at the head and bounces,
state 0 crosses and appends: one append per dequeue at most, the queue never
grows. (b) return state = head bit on every trip needs all four transit
entries and all four mark entries as passes, leaving nothing on letters for
the dequeue. (c) design J: `(0, x) = R L 0` (dequeue a 0, leave a reflector
`R` of its own), `(0, X) = < R 1` (dequeue a 1 and go on as an appending
crossing), state 1 crosses with a toggle, `(1, q) = X L 0`. Small (about 17
entries) but the far end sees one kind of arrival, so the grill comes from
the toggle only, and with every crossing appending the grill is
`(0 1)^(n+1)` (even crossings) or flips the older cells (odd). Needs one
crossing per run that does not append.

### Probes [ran] (`../scripts/grill/recut-2x12/probes.py`)

- `python3 probes.py loop`: the register's answers to a return in state 1,
  with a word side that replies by script. All-1 plan, replies `1000`: trips
  `1 0 1 0 1 0 ...` (a conditional 0-trip, then the plan complemented).
  Replies `1010`: `1 0 1 1 1 1 ...` (no complement). Replies `0100`:
  `1 1 0 1 0 1 0`. A 0-trip answered in state 1 reads `(1, q)`. As derived.
- `python3 probes.py far`: **a far end in two entries and no symbol.** With
  plain crossings in both states and `(0, a) = x L 0`, `(0, A) = X L 0`, keep
  the last cell in transit form `a` as a placeholder: `(1, a) = A R 1`,
  `(1, q) = a L 0`. A lone 1-command turns the placeholder into `X` and
  writes a new one; a 0-command arrives in state 0 and runs the *return*
  entry `(0, a) = x L 0` on it, and its spurious 1 writes the new one. So
  `I -> X`, `Z -> x`, checked on four command strings. It needs `(1, a)`
  free: no return in state 1 over `a`, no zig-zag bounce on `a`. Both known
  letter schemes (`D1`, `D6`) use `(1, a)`, so neither can take it.
- `python3 probes.py j`: design J with an end mark, 11 symbols, 19 entries
  (18 instructions and the halt; `utmost parse` agrees), spec
  `2RB2LA1LA4RA3LA4RA5LA4RB6LA7LA---_aLA0RA1RB4RB---5LA9RB8RB------9RB`
  (symbols `q p P > < r x X a A e`). Reads by state 0 at the head
  (`(0, x) = r L 0`, `(0, X) = < R 1`), halts on `(0, e)` exactly when a
  dequeue finds no cell. 141 random systems against its own reference (a 1
  toggles the queue and appends one cell per crossing): 38 halt, 103 run on,
  6,224 dequeues, 19 entries used. **Not a Grill Tag machine**: its queue is
  `(0 1)^N`, no information but a length. It shows what reading and halting
  cost when the far end sees one kind of arrival (19), and so what the
  second kind costs (the rest).

### Why the letters cost twelve entries [hand]

The far end has to tell two arrivals apart (two letters, or an append and a
close), and the state is the only thing a trip carries. So state 0 has to
get across the word.
- If both states cross a resting letter plainly, the four entries on the
  resting pair are crossings, two on the transit pair are the return, and
  the two left are state 1 on a transit letter. A cell in transit form
  exists only behind a head that is on its way out, so nothing can leave
  the *head* in a form of its own, and no entry can dequeue. (State 1
  coming back over transit letters meets the last cell first, not the head.)
- So state 0 on a resting letter is not a plain crossing, and state 0 gets
  across by a second resting pair with a conversion each way (`D1`, the
  `(2, 13)`) or by arming and a zig-zag (`D6`). Both use all twelve entries
  on six symbols.
- Register symbols as letters are free only as persistent gates: `p`/`P`
  in the word are never consumed, block state 0, and turn a state-1 visit
  into a state-0 visit and a state-1 visit. They are one more stage of the
  register, not a letter.

### Where it stops [hand, with the counts above]

24 entries. Register 5, letters 12, marks 4 (three passes and the block)
leave **3** for the far end, the halt, and whatever starts the state-0
crossing.
- `D1` letters (the `(2, 13)`): four far-end events (open, append, close,
  halt) on two forms of the end, and the append writes a new end: 5. Short
  by 2. With the blank as `q` an end form cannot be the bare blank, because
  one of the two forms is always met in state 0 and `(0, q)` is the
  register's.
- `D6` letters: append a filler, append the delimiter, a new placeholder,
  the reflector that starts the zig-zag, the halt: 5. Short by 2. `(1, q)`
  cannot be both the reflector and the writer of new cells; `(1, p)` as the
  reflector (consumed 1 written `p`) works for the zig-zag and leaves a `p`
  in the mark row, which no later state 0 passes.
- So the gap at twelve symbols is one symbol (two entries), the same on
  both letter schemes, and the three things found here do not close it:
  the transit placeholder (saves a symbol only where `(1, a)` is free), the
  register's branch on a return in state 1 (its conditional 0-trip needs
  the mark row to pass state 1 leftwards, which is the block's entry), and
  reading by state 0 (J: cheap, but then state 0 never reaches the far end).

### Leads not run [hand, speculation marked]

1. **Register symbols as the 1-letter.** `P` at rest, `p` armed, `q`
   consumed have the shape of `D6`'s 1-letter for free: `(1, P) = p R 1` is
   the crossing, `(0, p) = P L 0` the return, `(0, P) = p L 0` arms,
   `(1, p) = q R 0` is `D6`'s read 1 to the letter. With a 0-letter whose
   arming entry is `(0, x) = i L 1`, a read 1 followed by a 0 is
   `p x -> W i` where `W` is what `(1, q)` writes: consume and arm the
   spacer, in no entries. Letters would cost 6, not 12. What stops it: state
   0 never passes a register cell (it arms or disarms it and turns back), so
   a state-0 arrival at the far end comes only by hopping through every
   1-cell of the word, which leaves them armed (the prefix-XOR of item 5);
   and a new `P` is written only by `(0, q)`, so every appended 1 needs such
   an arrival and comes out armed. The word's 1-cells then act as a second
   register. I could not turn that into a queue. Speculation: a design in
   which that second register is the intended data structure.
2. **J as a machine for another system.** J (11 symbols, halts) runs
   "dequeue; on a 1, `c` times: complement the queue and append a 1". With
   `c` odd, a block appended in one phase is the grill `0 (1 0)^k` after the
   next complement, but in the complemented phase the machine fires on the
   logical 0s. Not Grill Tag under any coding I found; whether the system is
   universal by itself is not known to me.
3. **A far end that never meets state 0.** The second arrival is what costs
   the six extra letter entries. A system whose appendant needs one kind of
   cell, or two kinds that alternate strictly with an even number of
   crossings and an odd number of cells, would fit J's skeleton with five
   entries to spare.
