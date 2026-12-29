# Binary tag systems as the intermediate model

Started 2026-12-28. Lane: can a standard UTM at an open cell (`(12, 2)`,
`(7, 3)`, `(4, 4)`, `(3, 7)`, `(2, 12)`) be built on a *binary tag system*
(two letters `b`, `c`, rules `b -> b`, `c -> u`, deletion number `d`), and
what does it cost against the walls of [`12x2.md`](12x2.md),
[`12x2-2x12-ideas.md`](12x2-2x12-ideas.md), [`2x12-parity.md`](2x12-parity.md),
[`grill/recut-2x12.md`](grill/recut-2x12.md)? Paradigms note
[`paradigms/README.md`](paradigms/README.md) §6 item 3.

Marks: **[ran]** run here, **[hand]** argued by hand, **[read]** read in a
source, **[open]** not settled, **[dead]** a design that broke, with the
point where it broke.

Scripts: [`scripts/bintag/`](scripts/bintag/).

## 0. Log

- Read Neary, STACS 2015 (LIPIcs 30, 649–661) and Halava–Salo,
  arXiv:2612.09469v2 (2026-12-06), both converted with `pymupdf4llm`.

## 1. The two sources **[read]**

**Neary 2015.** Alphabet `{b, c}`, rules `b -> b`, `c -> u`, deletion
`beta = 4p` for a cyclic tag program of `p` appendants (`10p` in the
halting version, Lemma 9). `|u| = beta * s` with `s >= 5 max(p, r)` (`r`
the longest appendant). Data bits are *objects* `<0> = bbubb`,
`<1> = bbbub`, garbage `<e> = bubbb`, all of length `beta s + 4`, so each
has shift change `beta - 4`: the *shift* with which an object is entered,
`(beta - 4m) mod beta`, is the cyclic tag program counter `m`. The `b`s in
front of the `u` inside an object pick which *track* (residue class mod
`beta`) of `u` is read, so the data bit is a phase too. `u` is the whole
cyclic program, laid out by tracks. Garbage grows exponentially.

**Halava–Salo 2026.** The same shape (`R(b) = b`, `R(c) = P = Ub`) with
`d = 24p`, `|P| = s d`, two equal-length variants of every token so that
one `c` can be kept off a forbidden residue class (the *guard*
`P[k-1] = c`, `P[jk-1] = b`, `k = d - 1`), which forces every PCP(4) match
to open in the intended place. All words have length `= 1 mod k` and end
in `b`, so the only halting word is `b`. Their worked example (a two-state
scanner) has `d = 5808` and `|P| = 2,498,534,041,344`. The guard is
for PCP and buys nothing on a tape.

## 2. Three views of one system **[ran]**

Bench: [`scripts/bintag/bintag.py`](scripts/bintag/bintag.py) (well under a
second).

1. **Letters.** The tag system as defined (`tag_run`).
2. **Chunks.** The word is a queue of chunks `B` (one `b`) and `U` (one copy
   of `u`), and a shift `z`, the number of cells of the front chunk already
   deleted. `U` entered at `z` reads *track* `z` of `u` (its letters at
   offsets `= z mod d`, `s` of them) and the next chunk is entered at `z`
   again, since `|u| = 0 mod d`; `B` at `z > 0` is skipped and `z` drops by
   one; `B` at `z = 0` is read, pushes `B`, and the next chunk is entered at
   `d - 1`. This is the form Neary's proof is written in.
3. **Phase.** Keep only the letters that will be read. A queue `T` of
   letters and a write phase `w = (length of the stream so far) mod d`:
   popping `c` pushes track `(-w) mod d` of `u` and leaves `w`; popping `b`
   pushes `b` if `w = 0`, then `w += 1`.

`check_views`: 300 random systems (`d` 2 to 7, random `u`), the letter-level
read sequence and the phase queue's agree read for read (13,481 reads, 272
runs halting). `check_neary`: Neary's `u` built from Table 1 for 300 random
cyclic tag programs (`p <= 4`, appendants up to 3 bits), run at chunk level
with runs of garbage `U` kept as counts; the data objects read, each with the
program position its shift encodes, agree with the cyclic tag reference for
4,231 reads, no mismatch. So the bench and my reading of Table 1 are right.

**What view 3 says.** The phase view is a cyclic tag system whose program
is the `d` tracks of `u` and whose pointer is `w`, with the two jobs of a
cyclic tag step split between the letters: `c` copies the current
appendant without moving the pointer, `b` moves the pointer without copying
(and writes one `b` at the wrap). The deletion number has become the length
of a program. Doing the deletion "structurally" by keeping only the read
letters is exactly this view, so the count of `d` reappears as a program
pointer, the thing every cyclic tag machine already pays for. Tracks have one
fixed length `s`, so appendants of different lengths need neutral padding,
and the only neutral padding is garbage: a `c` read at a phase whose track is
all `c` (Neary keeps one phase in four for it), or `p` `b`s, a full turn of
the pointer. That is where Neary's exponential garbage comes from.

**And view 1 read the other way.** A tag system with deletion `d` is a
cyclic program of period `d` in which entry 0 appends `R(x)` and the other
`d - 1` entries append nothing for either letter. Under ais523's
prefix-XOR register a program costs nothing in the table, so here the
deletion is free as well: the command string of one period is the latching
dequeue, the appends of `u` (live when `c` was read), the one append of `b`
(live when `b` was read), and `d - 1` blind dequeues, padded to `2^e`.

**Growth [ran].** [`scripts/bintag/growth.py`](scripts/bintag/growth.py):
the binary tag word grows by a factor of about `s` per pass. For `C = (1),
(0 1)` on `1 1` (`d = 8`, `|u| = 80`) the word has `6.7e6` letters at the
14th simulated cyclic tag step; for a 4-appendant program (`d = 16`,
`|u| = 320`), `8.8e6`. A machine running Neary's system can be checked in
simulation for a dozen cyclic tag steps at most, against tens of thousands
for the systems of the existing machines.
