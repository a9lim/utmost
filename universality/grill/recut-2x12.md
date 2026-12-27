# Recut at two states, twelve symbols

Started 2026-12-26. Goal: a standard universal machine with 2 states and 12
symbols (explicit halt, finite support, blank on both sides), or the exact
entry count where the attempt stops. Code: `../scripts/grill/recut-2x12/`.
Marks: **[ran]**, **[hand]**, **[open]**.

**Status (kept current):** just started; nothing run yet.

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
