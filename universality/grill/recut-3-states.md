# Recutting ais523's `(2, 14)` machine for three states

Started 2026-12-25. Goal: a standard universal machine with three states and
at most eight symbols that simulates Grill Tag (or a superset: `a vd vt`,
cyclic tag). Scripts: `universality/scripts/grill/recut-3/`.

Status line (kept current): **a machine at `(3, 8)`, `G38`, 23 entries,
tested against Grill Tag (section 5); not proved.** It takes every word and
every program whose command string `sum (n_i + 1)` has length `2^m` (the
weaker target the coordinator set on 2026-12-25; one run of free length
brings any program there). Also `G39` at `(3, 9)`, 26 entries, every
program and every word (section 3). History: the first attempt was stopped
on 2026-12-25 at 18:13 by method (95 minutes of thought, no tool call,
nothing on disk); the second, the same evening, is the log from section 1.

Marks: **[ran]** a short simulation was run, **[hand]** argued by hand,
**[open]** not settled.

## 0. The entry budget of the original

`(2, 14)` uses 26 entries: 6 on the register (`e p P q`), 20 on the word
(`_ o < > i I a A x X`). `(3, 8)` has 24 entries, one of which must be the
halt, so 23 instructions at most.

Log of designs follows, newest last.

## 1. Second attempt: bench, and the skeleton D3a

**Bench [ran].** `../scripts/grill/recut-3/bench.py` reuses the sibling
lane's harness (`../scripts/grill/recut-45/harness.py`: `Design`, Grill Tag
reference, register encoder, `check`) and adds `quick(design)` (eleven tiny
systems, first failure printed) and `show(design, runs, word)` (trace).
Self-check: the `(2, 14)` on the wiki example halts after 7959 steps with 19
dequeues agreeing; `M47` and `S56` pass the eleven small cases.

**Fixed part.** Register in three states `L R0 R1` on `_ 0 1`, 7 entries
(section 1 of `recut-4-5-states.md`). That leaves `(R0,_)`, `(R1,_)` and
three entries per further symbol: 17 in `(3, 8)`, one of them the halt.

**Roles on the word symbols [hand].** Four jobs want a state on `S`/`T`:
the return (`L`), an appending crossing, a second crossing (non-appending,
or appending the other symbol), and the read of the head cell at a dequeue.
Three states give three. The designs of the sibling lane spend a fourth
state (`Q`) on the head read. So with three states one of the four has to
go, or be moved onto other symbols.

**Skeleton D3a, 20 entries in `(3, 7)` [hand, not yet run].** Drop the
second crossing. Symbols `_ 0 1 S T X Y`. Tape `_ PROG Y^k [X] word`. A
consumed cell becomes `Y` (was 1: garbage, and the gate is open) or `X` (was
0: gate closed).
- `c = 0`: `R0` passes `Y`, turns back on `X`, crosses `S T`, appends at `_`.
- `c = 1`: `R1` passes `Y`, turns an `X` into `Y`, and lands on the head
  cell: `S -> X`, turn back; `T -> Y`, go on right as `R0` (the dequeue of a
  1 makes the first append); `_` halts.
- `L` passes `Y S T`.
7 + 5 + 5 + 3 = 20, and `(L, X)` is never reached. The run would be
`1 0^(2n)`.

**What D3a lacks [hand].** With one crossing type the appended cells cannot
be a grill:
- no inversion: every append writes the same symbol;
- inversion on every crossing (by `R0` or by `L`): the new cells come out
  `a ā a … a` as wanted, but the old word is inverted `2n + 1` times, an odd
  number. Then the symbol read at a dequeue is the *difference* to the
  previous cell (inversions preserve differences), and in differences every
  appended grill is `1^(2n+1)`: nothing but ones is ever appended.
- `2n + 2` appending crossings: appendant `(01)^(n+1)`; all appended
  material concatenates to `0101…`, one counter, not universal.
So a grill needs, per run, an odd number of inverting crossings that do not
append (or an append of the other symbol). The spare is `(L, X)` and the
three entries of an eighth symbol. Padding is also still missing. [open]

## 2. Why one crossing state cannot do it, and the case-toggle scheme D3c

**One crossing state is not enough, whatever the coding [hand].** In D3a
every trip to the right end is the same state `R0` over the same symbols,
so the right end cannot tell the first crossing of a run from the others,
and a right-end marker can only be advanced by crossings (it cannot be
reset from the head end). Uniform crossings give, per run, `(ā a)^k`, a
constant run, or all-ones in difference coding; each of these concatenates
to a stream with no boundaries. Tried and dropped by hand: an end marker
toggled per crossing (appends every second crossing: constant runs), a
"fresh" appended symbol converted one crossing later (same parities as
before), difference coding (needs two append symbols or a remembered mode),
position-parity coding (needs an inversion at blocked dequeues too).
So the four roles of section 1 are all needed.

**A second language that helps later [hand].** Appending `(10)^n 0` instead
of `0(10)^n` is Grill Tag on the word `w ++ [0]`: the machine's queue is
always the reference queue with one more `0` at the end. When the reference
empties, the machine reads that `0`, appends nothing and empties too.

**The case-toggle scheme D3c [hand, to be run].** Two letter pairs for the
word, `s t` (at rest) and `S T` (crossed). An `R` state crossing the word
turns `s t` into `S T` (inverting), and `L` on the way back turns `S T`
into `s t`. Then:
- `(R0|R1, s|t)`: two crossing types (4 entries); `(L, S|T)`: return (2).
- `(L, s|t)` is reached only where `L` meets a cell no `R` state has
  crossed, and `(R0|R1, S|T)` only where an `R` state meets a cell `L` has
  not passed. So an upper-case cell standing in the word is a **gate**, and
  it is the marked head cell: `(R0,S)` turns back, `(R0,T)` passes writing
  the lower-case letter that `L` re-marks on its return, `(R1,S)` and
  `(R1,T)` are the handler.
- **Head read by a bounce:** `(R1, gate) -> X R L` puts `L` on the next
  cell; `L` toggles its case (marks it) and walks home. If `X` is upper
  case, `L` lowers it on the way: the old gate is consumed.
- **Garbage needs no symbol:** consumed cells are lower-case letters left
  of the gate, crossed and inverted like word cells (as in `M46`).
- **Halt:** an end marker `W` after the word. `(R0,W)` writes the new cell
  and steps right, `(R0,_)` rewrites `W`; `(R1,W)` turns; the bounce on an
  empty word puts `L` on `W`: `(L,W)` is the halt.
Count: register 7; `R0` on `s t S T W _` 6; `R1` on `s t S T W` 5; `L` on
`S T s t W` 5: **23 entries, 8 symbols** (`_ 0 1 s t S T W`), `(R1,_)`
spare. The roles are all placed. What is open is whether the two handler
entries `(R1,S)`, `(R1,T)` and the choice of marks can give a language with
a dequeue, a grill and padding. [open]

## 3. `G39`: a complete three-state machine in `(3, 9)` [ran]

The handler problem of D3c (section 2): the stopped form and the
closed-since-the-dequeue form are both made by the same entry (`L` marking
a lower-case cell), so with gate letters `S T` alone they are one form, and
then the run with a 1 needs one handler call more than the run with a 0.
A third gate symbol that `L` passes unchanged (`V`, three entries) removes
it. Symbols `_ 0 1 s t S T W V`, states `L R0 R1`:
- gate `T` (head was 1): `c = 0` crosses inverting and appends a 0;
  `c = 1` writes `V`, crosses without inverting, appends a 0 (the stop).
- gate `S` (head was 0): `c = 0` turns back; `c = 1` writes `V`.
- gate `V` (ready): `c = 0` turns back (padding); `c = 1` dequeues by the
  bounce.
Run `n` is `1 0^(2n) 1 0^j`, any `j`. The appendant is `(10)^n 0`, so the
tape holds `w ++ [0]` (section 2). 26 entries of 27, `(R1,_)` unused:
`0RB1LA2LA5LA6LA3LA4LA---8LA_7LA1RB2RC6RB5RB5LA4RB5RB8LA_---2RC1RB5RC6RC8LA8RC5RB5RA`
Test (`../scripts/grill/recut-3/designs3.py`): the eleven small cases, then
400 random systems (runs from `[0,0,0,1,1,2,3]`, one to six runs, words of
zero to eight bits): 244 halt, 156 run on for 300 dequeues, the unread word
agrees with the reference at every dequeue (49,269 compared). It takes
every program and every word. It ties the known `(3, 9)`; it does not move
a cell.

**Target relaxed by the coordinator (2026-12-25, while `G39` ran).** A
machine that is right on every program whose command string has length
`2^m` is enough (a compiled program has a run that is never read on a 1 and
may be given any length), and more generally on the programs and words the
compile produces. So padding is not needed. Next: `(3, 8)` without it.

## 4. `G38`: three states, eight symbols, 23 entries [ran, small cases]

**The idea that removes the second inversion and the third form at once
[hand].** In D3c with gate letters `S T` only, "stop" leaves the gate `S`,
which is also the gate after reading a 0. So after a run with a 1 the
machine sits where it would after reading a 0, and the *next* run passes
idle before its last command dequeues. That is a lag of one run per 1. It
is harmless exactly when the cell Grill Tag reads next is a 0, since a 0
does nothing whatever its run. In everything Grill Tag appends a 1 is
followed by a 0. So: let a 1 on the tape stand for the pair `1 0`.

**Skip tag.** Read a cell with run `i`; on a 0 do nothing; on a 1 append
`1^n 0` (`n` the run) and skip run `i + 1`. With `mu(Q)` = the Grill Tag
queue `Q` with the 0 after each 1 dropped, skip tag on `mu(Q) ++ [0]`
tracks Grill Tag on `Q`: a grill `0 (10)^n` is `0 1^n` under `mu`, and
appending it one cell late (`1^n 0`, queue `++ [0]`) is the shift of
section 2. No inversion is left anywhere: the appended cells are `1`s and
one `0`, written by the two crossing types.

**Machine.** Symbols `_ 0 1 s t S T W`, states `L R0 R1`, start `L` on the
blank left of the register. Tape `_ REG S mu(Q)++[0] W` (lower case).
- `c = 0`: gate `T`: cross, append a 1. Gate `S`: turn back.
- `c = 1`: gate `T`: cross, append a 0, gate becomes `S`. Gate `S`:
  dequeue (the bounce: `L` marks the next cell `S` or `T`, or halts on `W`).
Run `n` is `0^n 1`. Command string length `sum (n_i + 1)`, which has to be
`2^m`; a run that is never read on a 1 can take up any slack, of either
parity. 23 entries (22 instructions and the halt), `(R1,_)` unused:
`0RB1LA2LA5LA6LA3LA4LA---_7LA1RB2RC5RB6RB5LA4RB6RB_---2RC1RB5RC6RC5RA3RC5RB`

**Encoder.** `mu` needs every 1 followed by a 0, which a given start word
need not satisfy (`11`). The encoder in `../scripts/grill/recut-3/g38.py`
runs Grill Tag for `len(word)` steps first (always possible, total), so
that every remaining cell was appended by Grill Tag, and rotates the
program to the pointer reached. [the Lean side of this is not looked at]

**First run [ran].** `g38.py`: ten small systems (three halting, seven
running on for 80 dequeues), the unread word equal to `mu(Q) ++ [0]` of
the reference at every dequeue. Passed as first written.

## 5. `G38` tested [ran]

`../scripts/grill/recut-3/test.py` (3 s). Reference: `grill_steps` of the
sibling harness, the queue `Q` before every Grill Tag dequeue. The machine
is watched at each of its dequeues (entry `(R1, S)`); its queue is the
lower-case cells right of the gate. Checked: machine queue `= mu(Q) ++ [0]`
at every Grill Tag step it does not skip (no `++ [0]` when `Q` ends in a
1, which only a start word can); the step it skips reads a 0; it halts,
two dequeues after `Q` is empty, exactly when Grill Tag halts. An
undefined entry is an error in the bench, so `(R1, _)` is checked unused.

| set | systems | halt | run on | dequeues compared |
|---|---|---|---|---|
| edge cases (empty word, `[0]`, `[15]`, sixteen runs, `1^8`, ...) | 15 | 9 | 6 | |
| random, any word, encoder runs `len(word)` Grill Tag steps | 300 | 152 | 148 | 13,792 |
| random, words without `11`, encoded as they are | 300 | 174 | 126 | 12,728 |
| wider (one-off): up to 14 runs, runs up to 9+, words up to 16 bits, 250 steps | 400 + 400 | 114 + 120 | 286 + 280 | 82,586 |

Random programs: one to nine runs from `[0,0,0,1,1,2,3]`, one run
lengthened so that the command string has length `2^m` (lengths 1 to 32
in the test, to 64 in the wider one); words of zero to ten bits. "Run on"
is 150 Grill Tag steps. Repo parser: `states=3 symbols=8
active_instructions=22 has_halt=true`. Four cases were also run through
`cargo run -- run` with the same tape: 108, 20 and 100 steps to the halt
in both simulators, and a timeout in both on `[1,1]`, `011`.

**What is covered and what is not.**
- Every word: yes, through an encoder that runs Grill Tag for `len(word)`
  steps and rotates the program. Words without `11` need no such step
  (direct encoding, also tested). A word with `11` encoded directly is
  wrong: after the first 1 the machine skips the run the second 1 needs.
- Programs: only command length `sum (n_i + 1) = 2^m`. No padding exists in
  this machine: a `0` is neutral only on a closed gate, and whether the
  gate is closed after a run's `1` depends on the data.
  Freedom needed from the bridge: **one run of arbitrary length** (each
  unit of length adds one command, so either parity is reachable). No
  condition on the number of runs.
- Not a `GrillTagUTMWitness` as that structure stands (it asks for every
  program).

**Argued by hand, not run as such.** That skip tag on `mu(Q) ++ [0]`
tracks Grill Tag (section 4; the test is the evidence); that the invariant
"no `11`, last cell 0 or empty" is kept by Grill Tag steps; that `R1`
never meets a blank (there is always a gate cell and a `W`).

**What a proof would need [hand].** Invariant of the tape at rest:
`_ REG g* G u* W`, `g*` lower-case garbage, `G` in `{S, T}`, `u*` the
lower-case queue. Four macro steps (`c` in `{0, 1}` times gate in
`{S, T}`), each a sweep of the register followed by one of: turn at the
gate; cross and append; bounce. The register lemma of `M2N14` does not
carry over as is (three states, blank as the left end, no quirk), but it is
the simpler register.

**Why not `(3, 7)` this way [hand].** Without `W` the two appends take one
entry each and the table is 21 entries, all of `(3, 7)`, with no entry
left for the halt: the bounce on an empty word lands `L` on a blank, which
is the register's turn.

## 6. Where the entries of `G38` go

| job | entries |
|---|---|
| register (`L R0 R1` on `_ 0 1`) | 7 |
| two crossing types over lower case (`R0`, `R1` on `s t`) | 4 |
| return, upper to lower (`L` on `S T`) | 2 |
| mark: head read, and re-mark of a passed gate (`L` on `s t`) | 2 |
| gate: closed turn, open pass, stop, dequeue (`R0 R1` on `S T`) | 4 |
| end: append 1, append 0, restore `W`, halt | 4 |

The sharing that made it fit: (a) garbage is word letters, no symbol;
(b) the head read is `L`'s entries on the case no `R` state left behind,
so it costs two entries and no state; (c) the mark that reads the head is
the same entry that restores a gate after a pass, which is also what makes
"stop" free (the pass writes the other letter); (d) the language was bent
to the machine (skip tag), which removed the inversion and the third gate
form together.

## 7. Left for whoever picks this up

- The Lean side: a three-state register lemma, the four macro steps of
  section 5, the skip-tag relation to `GrillTag.step` (one or two steps per
  machine dequeue), and the encoder's `len(word)` Grill Tag steps. None of
  it is written.
- Skip tag is independent of the three-state layout: it removes the second
  kind of trip (section 7 of `recut-4-5-states.md` counts three entries for
  it) from any design whose stop leaves the gate in the same form as a
  read 0. Not tried on `(4, 5)` or `(5, 4)`.
- `G38` has no padding and I found no place for one: the only neutral
  command is `0` on a closed gate.
