# New paradigms for the universality frontier: a reasoning pass

2026-12-25. The question was whether the standard-universal frontier can be
lowered by something other than squeezing the known designs: a new paradigm or
a new intermediate model, found by reasoning, with any finite search written
up as a proposal instead of run.

No machine came out of it and no cell moves. This note keeps what was learned
so the next attempt does not start from zero. Seven parallel avenues were
assigned to subagents and cut off before any of them reported (section 6);
everything below is from the main session.

Marks: **[ran]** a short check was run (`scripts/paradigms/probe_tokens.py`,
a few seconds); **[hand]** argued by hand and not run; **[open]** not settled.
Unmarked statements of analysis are [hand].

## 1. The semi-weak machines sit below the frontier in every column

Woods and Neary, *Small semi-weakly universal Turing machines*, Fundamenta
Informaticae 91 (2009) 161–177
(<https://mural.maynoothuniversity.ie/id/eprint/12415/1/Woods_SmallSemi_2009.pdf>),
give three machines that simulate cyclic tag systems with the list of
appendants repeated forever on the left of the data:

| states | semi-weak | standard frontier | room in the next cell down |
|---|---|---|---|
| 2 | `(2, 13)`, 25 rules, no entry free | `(2, 17)` | `(2, 14)` 2 entries, `(2, 15)` 4, `(2, 16)` 6 |
| 3 | `(3, 7)`, 20 rules, no entry free | `(3, 9)` | `(3, 8)` 3 entries |
| 4 | `(4, 5)`, 17 rules, two entries free | `(4, 6)` | `(4, 5)` itself |

Each erases an appendant as it reads it. That is why they are small: nothing
is restored, there is no pointer into the program, and the front of the data
is where the erased stretch ends. A standard machine made from one of them
with the room in the last column would be a new cell.

The three tables are transcribed in `scripts/paradigms/wn.py` (λ is `l`, the
slashed zero ∅ is `o`, the slashed one 1̸ is `s`). **[ran]** The `(3, 7)`
table tracks a cyclic tag reference on 40 random systems, comparing the data
word each time the machine arrives at the data front. The other two tables
are transcribed and not validated.

## 2. What a finite tape takes away

**The program symbol is never written.** In `(3, 7)` no entry writes ∅, in
`(4, 5)` none writes 1̸, and each appended symbol uses one up. On a finite
tape the stock runs out.

**Some step has to duplicate.** If every cell that is read is written once
somewhere else, the amount of content on the tape is conserved, the tape is
bounded and halting is decidable. A cyclic tag word can hold the same
appendant many times, so some step has to leave one copy and carry another.
Moving is cheap (erase as you read). Copying needs a mark for how far the copy
has got, and a restore, unless the mark is itself the residue that is wanted.
Several layouts below failed for exactly this reason: they looked free because
they had quietly stopped duplicating.

**The two free entries of `(4, 5)` cannot make it standard.** [hand, last step
not proved] Let N be the number of 1̸ cells. No rule writes 1̸, and the free
entries `(u3, 1̸)` and `(u4, 1̸)` fire only on a cell that already holds one, so
N never grows under any completion. States `u3` and `u4` are entered from `u1`
or `u2` only by `(u2, 1̸) → λ L u3`, which lowers N. So a run has at most N₀
print cycles, N₀ being the count on the initial tape. Inside `u3`/`u4` every
old entry moves right until the blank and returns to `u2`; a new entry can
move left once, where it meets the cell the carrier has just rewritten and
either prints there, returns, or loops on two cells. After the last print
cycle the machine is its `u1` and `u2` columns, which write neither 1 nor 1̸
and use up a 1 whenever `u1` reads one. Once those stocks stop changing the
head reads only 0, λ and B, with `u2` stepping left over a 1: a two-state
machine on three symbols and a wall. I take that as not universal and did not
prove it. This retires search S2 below.

The same count is a cheap filter for any patch of a table: a symbol that old
entries never write can only be kept by a new entry that reads it and writes
it back, so that entry has to carry the whole job.

**`(3, 7)` plus one symbol.** [hand, not closed] Call the new symbol N. ∅ is
still written by no old entry, so the count of ∅ and N cells together never
grows, and a completion that is not `(3, 7)` after finitely many steps needs a
new entry that reads N and writes N. A cell that `u2` leaves must be back to
its old value when `u2` returns, and the only entries with which `u2` walks
left and stays `u2` are B→0, z→1 and b→λ. So the reusable tokens are 0, 1 and
λ, and their outbound entries all stay in `u2`, which prints 0. **[ran]** A
plain 0 in the program region, met by `u2` walking left, becomes B, causes one
print-0 pass, is restored and passed. N itself can only be a token as
`(u2, N) → N`, which leaves no mark: `N R u3` prints 1 and finds N again in
the same state, forever; `N L u3` makes a pair with the cell to its left that
prints 1 and degrades within three uses into a loop. An entry from `u1` into
`u3` I did not exhaust. **[ran]** Also: `u1` walking right reads a
plain cell in the program region as data and erases it.

**`(2, 13)`.** Its data cells have three forms (plain, `r`, `ℓ`), the end of
the data carries a marker with two forms (`Bd`, `Bw`) and a symbol is printed
by a handshake: one trip arms the marker, the next prints 0 or 1 according to
which state makes it; a trip by `u1` that finds the marker unarmed ends the
appendant and restores the data to plain forms. **[ran]** Two plain cells in
the program region act as the pair 1̸1̸ (one 1 is printed), come back inert, are
re-armed by `u1`'s restore pass, and then `u1` walking right reads the left
one as a data bit. So reuse happens by itself, and without structure: every
plain cell to the right of the header where `u1` turns is armed again, and
the first one is then eaten as data. Not worked into a machine. **[open]**

## 3. Program to the right of the data

The one new layout that survived a first look. Put the appendants to the
right of the data, the next one touching the data's append end:

```
erased ...  [ data ]  [ next appendant ][ rest of program ]  blank ...
            ^ read here                                      ^ reprint here
```

- **Accept is a relabel.** A data bit 1 turns the next appendant into data
  where it stands. Nothing is carried.
- **The program rotates instead of being restored.** Every consumed program
  cell is carried to the far right and reprinted in program form. The program
  is a queue of exactly one period; there is no pointer and no restore.
- **Accept and reject are the same move** and differ in the residue: data
  form, or erased. This is the duplication step of section 2 with the mark
  being the wanted residue.
- The trips: data front to program front carrying the bit (once per
  appendant); program front to the blank carrying a cell and back (once per
  cell); program front back to the data front.

Two things that make it cheaper than it looks:

- *Phase-shifted alphabets.* Let the program at rest use the forms the data
  takes in transit, and the other way round. Then the boundary between data
  and program is the place where the carrier going right first meets a cell
  already in transit form. No marker cell is needed.
- *The residue holds the mode.* After each cell the head returns to the
  program front and finds the last residue: data form means keep accepting,
  erased means keep rejecting.

**Where it breaks.** The returning head reaches the read point through the
rest of the program, from behind. So the state that returns meets program
cells at rest in two roles: as a carrier it should pass them, as a reader it
should consume the first one. `(3, 7)` never has this conflict, because its
shuttle crosses data and its return state meets the program only at the cell
it should read (the ∅ of a pair). The ways out I found each cost something: a
return state of its own, a third family of residue forms, or separate mode
states that read while two other states carry. My naive count is five states
and seven symbols, about thirty entries, which is no new cell. **[open]**
whether a parity trick as in `(4, 5)`, or the destination marker of `(2, 13)`
holding the mode, removes the conflict without a state. The two-state column
has the most room for it.

Variants that fail, so they need not be tried again:

- *Leave the program static and activate blocks in place* (the data as a
  window moving over the program): each block exists once, so the word is
  bounded by one period. No duplication.
- *Print program copies at the far end, behind the data, and let them rejoin
  as the data front passes.* A copy behind the data can only be used after
  all data in front of it is consumed, so the blocks available must outnumber
  the bits pending, which fails as soon as the word grows.
- *Rotate lazily* (move a cell to the end only when the data front reaches
  it): conserves content. No duplication.
- *One queue with a finite-state revolution*: a block cannot be re-emitted at
  a second place in the same revolution.
- *Alternate the direction of the queue* (read left and append right, then
  the mirror image): needs the table twice.

## 4. Smaller things

**A bouncing program pointer is free at the system level.** [hand] Take a
2-tag system with k symbols, a program of k encoded productions followed by k
empty ones, and code each symbol as a one-hot word of length 2k with its 1 in
the first half. Read the program back and forth instead of cyclically. On the
forward pass the 1 at offset r meets production r. On the backward pass the
next symbol's 1 at offset r meets entry 2k+1−r, which is empty, so that symbol
is deleted. Two symbols per round trip, one production appended: the 2-tag
step. So a design may let its pointer bounce at both ends and never reset it.
At the machine level the marks then have to be undone on the way back, which
is the restore under another name.

**A delay line copies without marks.** A right sweep whose states remember
one cell (`(carrying x, reading y) → write x, carry y`) shifts a whole region
one cell right and inserts the carried symbol in front of it. The region stays
intact. It costs as many states as letters and no symbols. I found no system
that uses it to advance through a program.

**A carriage.** Program cells on both sides of a two-counter block `a^A b^B`;
the head fetches the instruction at one edge, carries it across the block and
deposits it at the other, so the block walks through a static row of
instructions and its position is the program counter. Fetching a blank turns
the walk round by itself. One instruction kind takes four states and carries
no information; two kinds take six. What is missing is a control structure
that makes a back-and-forth row of two instruction kinds universal. **[open]**

## 5. Searches that could be run

None was run. None is narrowed to the point where I would spend budget on it:
the test needs a guess at where the new symbols sit on the initial tape, and
without a hand design that guess is the weak part.

The common test: complete the table lazily (branch only when an undefined
entry is read), start from a finite tape with K copies of the program and the
new symbols placed by a small family of encodings, and keep a table if the run
still tracks the cyclic tag reference well after the K copies are used up.

| | space | size | what I expect |
|---|---|---|---|
| S1 | `(3, 7)` plus one symbol, three new entries | 49³ = 117,649 | negative (token argument, section 2); would retire the patch idea for `(3, 8)` |
| S2 | the two free entries of `(4, 5)` | 41² = 1,681 | retired by the counting argument; a run would only confirm it |
| S3 | `(2, 13)` plus one symbol, for `(2, 14)` | 57² = 3,249 | unknown; minutes in Rust |
| S3′ | `(2, 13)` plus two symbols, for `(2, 15)` | 61⁴ ≈ 1.4·10⁷ | unknown; needs lazy completion |
| S3″ | `(2, 13)` plus three symbols, for `(2, 16)` | 65⁶ ≈ 7.5·10¹⁰ | too large blind |
| S4 | the four free entries of the 16-instruction `(4, 5)` skeleton (`4x5.md`) | 41⁴ ≈ 2.8·10⁶ | negative; the skeleton's own system is decidable |

## 6. Avenues assigned and not explored

Seven subagents were given one avenue each and were stopped by an accidental
click 75 minutes in, during their reading. Nothing of theirs was on disk
(`AGENTS.md`, "Writing as you go", is the note that came of it). The avenues
are still open:

1. `(3, 7)` and `(4, 5)` semi-weak to standard. Section 2 covers part of it.
2. `(2, 13)` semi-weak to a standard `(2, 14)`–`(2, 16)`. The most room.
3. Binary tag systems as the intermediate model: Neary, STACS 2015 (`b → b`,
   `c → u`, deletion number 4p or 10p), and Halava and Salo, arXiv:2612.09469,
   "guarded" binary tag systems (halting by the word shrinking to `b`).
   *Explored 2026-12-28 in [`../binary-tag.md`](../binary-tag.md): the
   deletion becomes a cyclic tag program, and one letter controlling an
   arbitrary appendant needs a third command kind; retired.*
4. Machines that do not shuttle: in-place sweeps, iterated transducers, a
   driven automaton with a self-made background.
5. A fixed number of unbounded numbers: counters, FRACTRAN, Collatz-like maps
   (Kaščák's one-state linear operator algorithm with modulus 396; Schroeder's
   with modulus 144, 2026-09-28).
6. Copy-from-distance systems and machines with two letter classes.
7. The unsettled systems that the existing cheap tables compute (toggle core,
   units as markers, design 11, table P; `4x5.md`, `3x8-tag.md`, `2x16.md`).

The literature items in 3 and 5 come from a Gemini search and were not opened
by me; only the Woods–Neary paper was read. The same search found no standard
universal machine below the frontier of `README.md`; Schroeder's
20-instruction machine is in `(5, 5)`, a cell already on it.

If this is picked up again, my guess [speculation] is that 2 and 3 are the
best first two: 2 because six spare entries is the largest slack anywhere, 3
because it is a new intermediate model from this month that no machine has
been built on.
