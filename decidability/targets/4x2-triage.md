# (4, 2): triage of the 27 holes outside the `hE` group (2026-12-29)

One of about seven parallel lanes. Of the 96 open holes
(`../data/4x2-holes-left.tsv`), 69 rank once a frontier is exempt and lack
only `hE`. The other 27 (list below) don't rank even with an exemption, or
have no closed set holding their non-halting runs. This lane reads each of
the 27 by hand: a trace or two, what its non-halting runs are, what grows,
and where the rank's leftover transitions sit. Then the family table, most
promising first.

Marks: [ran] measured, [hand] by inspection or argument, [read] from an
earlier note, [lean], [open], [dead]. Probes in `../docket4x2/triage/`.

Numbering (`T1` to `T27`, the order of the list):

| # | machine | group | earlier notes |
|---|---|---|---|
| T1 | `---0LB_1LC1RD_1LA1LD_1RB0RB` | N | none |
| T2 | `---0LB_1RC0LC_1LA0RD_1LB1RD` | A | macro, aside2, walks |
| T3 | `---0LB_1RC0LC_1RD1LD_1LA0RB` | N | bounce |
| T4 | `---0LB_1RC0LD_1LA0RB_1RD0LC` | N | everywhere |
| T5 | `---0LB_1RC1RD_0RC1RB_1LA0LD` | T | counters, catd |
| T6 | `---1LB_1LA0LC_1RD0LC_0RC0LA` | AT | M6 (gliders, scounters) |
| T7 | `---1LB_1LA1RC_1RD0LC_0RC0LA` | AT | M7 (gliders, scounters) |
| T8 | `---1LB_1RC1LD_1RD0RB_0LA0LB` | AT | twoseg, walks, catd |
| T9 | `0LA1LB_0LC---_1LA0RD_1RC0RC` | A | none |
| T10 | `0LA1LB_0RC1RB_1LA0RD_0RB---` | A | blocks, aside2, walks |
| T11 | `0LB---_0LC0RC_0RD1LA_1RB0RB` | A | docket ("long glider") |
| T12 | `0LB---_0LC0RC_0RD1LA_1RB0RD` | A | none |
| T13 | `0LB---_0LC0RD_1LD1LB_1RB1LA` | N | bounce, guess, movers2 (clean bouncer) |
| T14 | `0LB---_0RC0LC_1LA0RD_0RB1RD` | A | aside2, structure |
| T15 | `0LB---_1RC0LC_0RD0LA_1LA0RC` | A | aside2, walks |
| T16 | `0LB---_1RC0LC_0RD0RA_1LA1RB` | N | docket ("bouncer"), bounce, span |
| T17 | `1LA0LB_0LC---_0RA1RD_1LD0RC` | T | twoseg, catd |
| T18 | `1LA0LB_0LC---_0RD0RA_1RC0RC` | T | tails |
| T19 | `1LA0RB_1LC1RA_0LD---_0RA0LC` | AT | catd |
| T20 | `1LA0RB_1LC1RA_0LD---_1LA0LC` | AT | catd, refine |
| T21 | `1LB---_0RC0LD_0RD1RC_1LA0LB` | N | bounce, span |
| T22 | `1LB---_1LC0RC_0RD0LA_0RB1RB` | T | repeat, tails |
| T23 | `1LB---_1LC0RC_0RD0LA_0RC1RB` | N | noclosed §7, garbage |
| T24 | `1LB---_1LC0RD_0LB1LA_1RB0RB` | AT | catd |
| T25 | `1LB---_1RC0LB_1LD0RB_1LA0LC` | N | bounce |
| T26 | `1LB---_1RC0RB_1LD1LC_1RB0LA` | N | bounce |
| T27 | `1LB---_1RC1LD_0RD0RC_1LA0LB` | N | none |

## Collatz watch

Nothing Collatz-like among the 27: translated cyclers, gliders, bouncers
and binary counters only.

## 0. Tools and the first pass over all 27 [ran]

- `survey.c` (`cc -O2 -o survey survey.c`): `survey SPEC L S [R SEED LMAX]`
  runs every start of span L and R random starts (span 8 to LMAX) for S
  steps and sorts the runs: H halts, C cycler, T translated cycler (two
  records in one state with the cells read between them equal), else U with
  how each end of the support moved over the second half (`-` not at all,
  `l` at most 3 cells, `s` under a third of the span, `L` more). Examples
  are printed with blocks repeated 3+ times as powers.
- `tr.py SPEC CONFIG STEPS [turns|ends|left|right|k]`: a trace in the same
  run-length form.
- `rkd.sh SPEC TAG [flags]`: `utmost rank` over the machine's evtc closed
  set (the learnt one when evtc finds nothing, or with `CLOSED=learnt`),
  `UTMOST_RANK_DUMP` on, into `dump/SPEC.TAG.txt`; `dsum.py DUMP...` groups
  the leftover transitions by side state (with its shortest word, the right
  one read from the head outward) and by state and symbol.

Outputs: `survey-L8.txt` (every span-8 start, 50,000 steps, plus 500
random), `survey-R.txt` (3,000 random starts of span 8 to 160, 200,000
steps), `rk-both.txt` (exempt rank with both frontiers, `--sweep`, 30 s),
`hmax.txt` (slowest halt from spans 6, 8, 10, 12).

First-pass picture (`survey-R.txt`, `sweeps-slowest.txt`, the turning points
of each machine's slowest halting start among 20,000 random ones of span 8
to 60): seven bouncers that grow at both ends for ever (T3, T13, T16, T22,
T23, T25, T26), three counters with log growth (T10, T15, T21), the two
S-counters with left gliders (T6, T7), and fifteen whose only non-halting
runs from these starts are translated cyclers (T1, T2, T4, T5, T8, T9, T11,
T12, T14, T17, T18, T19, T20, T24, T27), with transients that are bounces or
drifting zigzags. The exempt rank with both frontiers (`rk-both.txt`, 30 s,
`--sweep`, one thread) leaves 4 to 1,917 transitions; on several of the
fifteen they all sit in one right side state, a fixed word next to the right
end.

## T18 `1LA0LB_0LC---_0RD0RA_1RC0RC` (T): a drifting zigzag, two escapes [ran, hand]

The table in words: `A` walks left turning 0s into 1s (`A0 -> 1LA`) until
it meets a 1, which it erases (`A1 -> 0LB`). `B` halts on a 1 and on a 0
steps on left into `C`. `C` on a 1 erases it and turns right into `A`
(`C1 -> 0RA`); on a 0 it turns right into `D`. `C`/`D` then walk right in
pairs: `C` reads the first cell of a pair, `D` the second, and `D`
complements it (`D0 -> 1RC`, `D1 -> 0RC`), until a pair starts with a 1,
which `C` erases before handing to `A` on the second cell. So:

- **Halts** when `A`, having erased a 1, finds another 1 just left of it:
  the first `11` the left walk meets, unless the walk itself rewrote it.
- **Non-halting runs:** only the two escapes in evtc's set, `A:[0].*`
  (ones written into the left blank) and `C:.*[0]`, `D:.*[0]` (`0101...`
  into the right blank). Nothing else in 8,192 span-8 starts at 50,000 steps
  or 3,000 random starts to span 160 at 200,000.
- **Transients** are short: slowest halt 13, 25, 29, 72 steps from spans 6
  to 12, 591 from 20,000 random starts to span 60. The slow ones are a
  narrow zigzag (amplitude about 5 cells: an `A` walk of 3 to 6 cells, a
  `C`/`D` walk of 2 to 8) that drifts across the tape and back
  (`sweeps.py`: turning points drift from 0 to 13, back to -9, out to 25,
  back to -14, halt), rewriting what it crosses into `(10)^k` and `(100)^k`.
  Nothing grows except the escapes.
- **Rank.** evtc's set is three patterns, so the side automata are 2x2
  (blank or not); the sweep leaves 4 transitions with both frontiers exempt
  (`B:1[0]1 -> C`, `C:1[1]1 -> A`: the zigzag's two inner turns), 5 with the
  right, 7 with the left, 8 with none. The learnt set (18x4, 19x4) does
  worse (620, 591 left). Window refinements `--refine 'A:.*11[.].*'` and
  one- and two-cell windows on both sides: no rank (no exemption and both).
  What a rank lacks is a measure of the drift: the zigzag is a slow
  bouncer, and the cells it has rewritten (`(10)^k`, `(100)^k`) have to be
  told from raw input for the drift's reach to fall.

## T24 `1LB---_1LC0RD_0LB1LA_1RB0RB` (AT): crawlers that leave zero runs [ran, hand]

`A0 -> 1LB`, `A1` halts; `B0 -> 1LC`, `B1 -> 0RD`; `C0 -> 0LB`,
`C1 -> 1LA`; `D0 -> 1RB`, `D1 -> 0RB`. Over zeros the left walk `B`/`C`
writes `0101...` (`B0 -> 1LC`, `C0 -> 0LB`) until a 1: `B1` turns right,
`C1 -> 1LA` goes on in `A`, and `A` halts on a 1 or writes one and goes on
in `B`. The right walk `D`/`B` complements `0101...` (`D0 -> 1RB`,
`B1 -> 0RD`) until `B` meets a 0 and turns.

- **Non-halting runs:** translated cyclers only (46 evtc patterns): the left
  escape `B:[0].*`, `C:[0].*` writing `0101...` into the blank, and a right
  cycler of period 21 and shift 3 that leaves `(001)^k` behind it
  (`D:1101 0^12 [1]001` enters it at step 33: the right end
  `(01)^3 [0]` turns, `111` is erased to `000`, the left walk writes
  `(01)^3` back to the last 1, and the right walk restores the end).
- **Transients** (slowest 834 steps from 20,000 random starts to span 60):
  zigzag crawlers, a few cells wide, that move right through the input,
  turn into a left crawl, and so on. A crawl leaves **zero runs** behind it
  (`101 0^9`, then `0^11`, `0^18`, `0^22`, `00111 0^24` in the slowest run),
  and the next walk crosses a long run in one sweep.
- **Rank.** With both frontiers exempt, 27 left, all in one right side
  state, the word `001` (head, then `001`, then blank): `A:w[0]001 -> B`,
  `C:w[0]001 -> B` and `D:w[1]001 -> B` with `w` = `1`, `10`, `100`, ...,
  `1000000`, `10101`. The left side states for `1 0^k` saturate at k = 6,
  and `D:1 0^6 [1]001 -> B:1 0^7 [0]01` is a self-loop in the class graph:
  the bounce inside a zero run next to the right end. Exempting
  `ABCD:.*[.]001` moves all 27 to the next word in (`0001`), so the
  obstacle is the whole zero run, not one cell. A zero-run parity refinement
  (`--refine 'A:.*1(00)*[.].*'`): 30 left. What a rank lacks is a count of
  the zeros in the run, which only the walks that cross it lower; the run is
  raw blank-like material that the machine itself produces.

## T1 `---0LB_1LC1RD_1LA1LD_1RB0RB` (N): a transient zigzag bouncer [ran, hand]

`A0` halts, `A1 -> 0LB`; `B0 -> 1LC`, `B1 -> 1RD`; `C0 -> 1LA`,
`C1 -> 1LD`; `D0 -> 1RB`, `D1 -> 0RB`.

- **Non-halting runs:** one right translated cycler,
  `B:1^k[1]011 -> B:1^(k+1)[1]011` in 7 steps (hand: `B1 D0 B1 D1 B0 C0 A1`),
  with evtc's 161 patterns its phases over various left contexts. No other
  kind in the surveys.
- **Transients are bounces whose sweeps are crawls** (slowest 3,550 steps
  from a span-53 start; 269, 522, 531, 859 from spans 6 to 12). In one round
  (from `B:... 1^4 010 1^4 (01)^16 0[0]` at step 1704): a left crawl, 36
  steps per 6 cells, turns `(01)^j` into `1^(2j)` (`D:...(01)^14 [0]11011`,
  `B:...(01)^11 111010[0] 1^6`, ...), crosses the `1^4 010` blocks, eats
  into the junk at the far left, and a right crawl takes the ones back to
  `(01)^j` and lengthens the right end by 2 cells. Rounds take 300 to 400
  steps, growing; one more `1^4 010` block forms each round from the left
  junk. When the junk is gone the left crawl reaches the blank and `A` halts
  there (`A:[0]110 1^8 0 1^6 ...` at 3,550). So the bounce is fuel-limited
  by the left junk and never runs for ever.
- **Rank.** With both frontiers exempt, 215 left (294 at 20 s), **all in
  one right side state, the word `01`**: `C:w[1]01`, `A:w[1]01`, `D:w[1]01`,
  the right-end turn that starts each left crawl. Exempting
  `ABCD:.*[.]01` too moves all 215 to the next word in (`001`). So this is
  the bouncer obstruction again: each round's turn at the right end has to be
  paid for by the left junk the round eats, which no side automaton next to
  the head sees.

## T19 `1LA0RB_1LC1RA_0LD---_0RA0LC` and T20 `1LA0RB_1LC1RA_0LD---_1LA0LC` (AT): a `11` glider through zero runs [ran, hand]

The two differ only in `D0` (`0RA` against `1LA`) and behave alike.
`A0 -> 1LA`, `A1 -> 0RB`; `B0 -> 1LC`, `B1 -> 1RA`; `C0 -> 0LD`, `C1`
halts; `D1 -> 0LC`.

- **A `11` glider.** `A:[1]1 0^k -> A:0[1]1 0^(k-1)` in 3 steps (`A1 -> 0RB`,
  `B1 -> 1RA`, `A0 -> 1LA`): the pair moves right through zeros, one cell
  per 3 steps, leaving zeros. It reads nothing behind it, so at the right
  end it is the translated cycler `A:.*[1]1`, `B:.*0[1]`, `A:.*1[0]` of
  evtc's set (23 and 25 patterns). The other escape is `A` writing 1s into
  the left blank (`A:[0].*`).
- **Fill and unzip.** `A` on a 0 inside the tape walks left writing 1s over
  the zero run (`A:1 0^8 [0]011 -> A:[1] 1^9 011` in 9 steps); `A1`/`B1`
  then walk right turning `1^(2j)` into `(01)^j`, and a glider leaves the far
  end.
- **Transients** (slowest 3,158 and 2,679 steps from 20,000 random starts to
  span 60): the head works through the input as a narrow zigzag and gliders,
  and the tape fills with **zero runs** (`0^6`, `0^11`, `0^14`, `0^15` in
  T20's slowest run) that later fills cross whole.
- **Rank.** Both frontiers exempt: 32 and 23 left, all in the right side
  state `011` (`A:1 0^k [0]011 -> A`, `A:1 0^k [1]011 -> B`,
  `B:1 0^k [1]011 -> A`, k = 0 to 4 or 5): the left side states for `1 0^k`
  saturate, and the steps loop in the class graph. Same obstruction as T24:
  a count of zeros in a run the machine made itself.

## T9 `0LA1LB_0LC---_1LA0RD_1RC0RC` (A): a long-reach right cycler [ran, hand]

`A0 -> 0LA` (walks left over blanks, writing nothing), `A1 -> 1LB`;
`B0 -> 0LC`, `B1` halts; `C0 -> 1LA`, `C1 -> 0RD`; `D0 -> 1RC`,
`D1 -> 0RC`.

- **Non-halting runs:** the left escape `A:[0].*` (any run that gets `A`
  onto the left blank) and a right translated cycler of period 41 and shift
  3 that carries a block `(10)^5` with it and leaves `100` behind
  (`C:1101 (10)^5 0[0]` is in it from step 0: right records at 17, 18, 41,
  58, 59, 82, ...). Each period reads back 11 to 15 cells; evtc's 42 patterns
  are its phases with the left contexts met.
- **Transients** short (slowest 282 steps from span 60): zigzags that drift
  right with growing amplitude (turning points `-1 1 -2 10 3 11 6 10 7 17
  -3 ...`), rewriting the input into `(01)^k`, `(001)^k` and `(1000)^k`, then
  a left crawl that turns `(10)^2` into `1001` every 8 steps
  (`C:1 (10)^7 [1]011 -> C:1 (10)^5 [1]01101001`) until `B` meets a 1.
- **Rank.** Both frontiers exempt: 33 left, all in the right side state
  `101` (`B:w[0]101 -> C`, `D:w[0]101 -> C`, `D:w[1]101 -> C`, `w` in
  `1(0|10|100)*` up to 11 cells). Followed by hand with junk further left
  (`B:1110010100010001[0]101`, `D:0111010101010[1]101`,
  `D:011101000[0]101`), these halt in 76 and 134 steps or reach the left
  escape: the right end turns into a left crawl over the rewritten region
  `1(0|10|100)*`, whose length the side automata don't see, so the crawl
  loops in the class graph. The cycler is not what blocks the rank; the
  crawl's length is.

## T4 `---0LB_1RC0LD_1LA0RB_1RD0LC` (N): a block crawler [ran, read]

`A0` halts, `A1 -> 0LB`; `B0 -> 1RC`, `B1 -> 0LD`; `C0 -> 1LA`,
`C1 -> 0RB`; `D0 -> 1RD`, `D1 -> 0LC`. `D` walks right over blanks writing
1s (`D:.*[0]`, the right escape); evtc's other 17 patterns are short
cyclers at either end (`A:[1]1.*`, `C:1[0].*`, `B:[0]0.*` on the left).

- **Transients** (slowest 957 steps from span 53; 54, 98, 209, 211 from
  spans 6 to 12): a zigzag a few cells wide that drifts back and forth
  through the input and rewrites it into blocks `(0111)^k` and `(1011)^k`
  (`1^5 010 1^7 (0111)^5 10111[0]01 (10)^3` at step 449,
  `000110 (1011)^6 ...` at 870). It halts when `A` meets a 0 behind an
  erased 1 (`A:0[0]10001 (1000)^6 ...` at 957). Never leaves the input's
  span in the slowest run: the tape doesn't grow.
- **Rank.** Both frontiers exempt: 38 left, in the right side states `001`
  and `101` (`A:w[1]101 -> B`, `B:w[0]001 -> C`, `w` in `1`, `10`, `11`,
  `100`, `110`, `1101`): the zigzag's turn next to the right end, over the
  blocks it has written. Like T18, a drifting zigzag whose drift a rank has
  to measure.

## T5 `---0LB_1RC1RD_0RC1RB_1LA0LD` (T): a run shuffler [ran, read]

`A0` halts, `A1 -> 0LB`; `B0 -> 1RC`, `B1 -> 1RD`; `C0 -> 0RC` (walks
right over blanks: `C:.*[0]`, the escape), `C1 -> 1RB`; `D0 -> 1LA`,
`D1 -> 0LD` (walks left erasing 1s). evtc's other 9 patterns are one short
right cycler's phases (`A:.*0[1]11`, `B:.*[0]011`, ...).

- **Transients** (slowest 1,007 steps from span 56): `D` erases a run of 1s
  walking left, `A`/`B` rebuild it one cell over, so runs of 1s move and
  merge and the zigzag is as wide as the run it carries; runs grow
  (`1^7`, `1^11`, `1^14`, `1^15`, `1^17` in the slowest run) and zero runs
  between them too (`0^13`, `0^17`). Ends with `A` on a 0 (halt) or `C` on
  the right blank.
- **Rank.** Both frontiers exempt: 41 left, 32 of them in the right side
  state `001` (`A:w[1]001 -> B` with `w` = `1`, `10`, `11`, `100`, `101`,
  `111`) and 4 at `11`: the shuffle next to the right end. What a rank would
  read is the run lengths, which grow; a counter of runs, not of cells.

## T10 `0LA1LB_0RC1RB_1LA0RD_0RB---` (A): a binary counter with digits every third cell [ran, hand] [Lean decided]

**Update.** [The carry proof](4x2-counters4.md#t10-by-a-carry-through-the-low-digits-lean-decided) removes all low digits and ranks the remaining word by its length and first three bits.

The run from `A:11[0]` is a binary counter. A header `11` stands at the
left. Digit `i` sits at cell `3i` in a block `0 d 0` (cells `3i-1` to
`3i+1`), least significant digit first:

- `B` walks right over the header (`B1 -> 1RB`), and `B0 -> 0RC` lands `C`
  on digit 1.
- `C` on a 1 clears it (`C1 -> 0RD`), and `D0 -> 0RB`, `B0 -> 0RC` carry it
  three cells to the next digit.
- `C` on a 0 sets it (`C0 -> 1LA`). `A` walks left over the cleared zeros
  (`A0 -> 0LA`) to the header, and `A1 -> 1LB` hands it back to `B`.

Records come at the ruler times 13, 33, 78, 171, 360, 741, 1506, each
three cells further than the last. `B` never goes left of the header's
first 1, so anything left of `11` is inert. The other non-halting runs are
translated cyclers of `A` running off to the left (`A:[0].*` and kin, in
evtc's 9 patterns).

**A closed set for the counter, by hand.** Nine patterns
(`../docket4x2/triage/sets/<spec>.ctr`). Each has a free left end
(`.*11`), the cleared blocks `(000)*`, and the digits `(0(0|1)0)*` on the
right. `A`'s walk left is split three ways by its cell's residue mod 3,
so that `A`'s left and right counts of zeros stay aligned:

    B:.*[1]1(0(0|1)0)*            B:.*1[1](0(0|1)0)*
    B:.*11(000)*[0](0|1)0(0(0|1)0)*
    C:.*11(000)*0[01]0(0(0|1)0)*  D:.*11(000)*00[0](0(0|1)0)*
    A:.*11(000)*[0](000)*10(0(0|1)0)*
    A:.*11(000)*0[0]00(000)*10(0(0|1)0)*
    A:.*11(000)*00[0]0(000)*10(0(0|1)0)*
    A:.*1[1](0(0|1)0)*

These patterns pass `utmost rank --closed`'s check, so they hold no
halting configuration. Joined with evtc's 9 patterns (`sets/<spec>.evctr`),
they settle every start configuration up to span 10: 2,681 lie in the set,
11,419 halt, and 8,244 enter it, the longest in 283 steps. This is the
closed set that movers2's survey found missing.

**The rank over it.** `--sweep` over 11x9 sides leaves 88. Token sides
(3.1.1, 39x38) leave more (433 `B0R` and 394 `A1L`). The leftovers are
`A1L` and `B0R` at the header, `A:1[1]001`, `A:11[1]0001`, `A:1000[1]11`:
the counter's turn at the header with a right side out of alignment.

**What's still outside.** The frontier exemption fails its audit at
`D:11000100[0]`. From there the run is a second counter. Its top block is
`101` rather than `0d0` (`B:[1]1 0^7 10101`, `B:[1]1 (010)^3 101`), and
the carry into it pushes a misaligned lone 1 right by three cells a cycle
(records `C:11 0^{3k} 1 0^4 [0]` at 57, 160, 357). Random starts (U-l 201
of 3,000 in `survey-R.txt`) show more such tops behind long garbage. So
the closed set needs the counter with every top it can carry: the aligned
digits followed by a short regular set of tops. That is the next step
here [open]. It looks within reach by hand. The counter is a clean
ruler-sequence binary counter, so the rank past it will want digit
values, as H5's LP and the h6 lane's counter do.

**The sentinel, and a closed set that settles span 10 [ran, hand].** The
second counter's top block `101` is a sentinel. When the carry overflows
into it, the run goes `B` over its `1`, `C` clears its last cell, `D`, `B`
and `C` write a 1 three cells on, `A` walks back to the sentinel's first
cell, and `B`, `C` and `D` clear that one too. The sentinel then sits one
block higher (`p, p+1, p+2 = 101` becomes `p+3, p+4, p+5 = 101`), and the
digits restart from zero.

`sets/<spec>.ctr2` has 28 patterns:

- the nine above, with the digit tail `T = (0(0|1)0)*(101)?`;
- three for `A`'s walk left when every digit is 0 under the sentinel;
- sixteen for the crossing, written out step by step.

The set passes `--closed`'s check. Joined with evtc (`sets/<spec>.evctr2`),
it settles every start up to span 10 (2,868 in the set, 11,419 halt,
8,241 enter). With both frontiers exempt, the exempt audit to span 10
passes too (4,092 starts: 950 halt, 3,142 enter). So T10 has its closed
set, and the open part is the rank alone. Results:

| sides | search | levels | left | where |
|---|---|---|---|---|
| plain 16x13 | sweep, none exempt | 11 | | |
| plain | sweep, both exempt | 6 | 109 | `A1L` 79, `B0R` 30 |
| token | sweep, both exempt | 37 | 465 | |
| plain | plain search | 11 | 449 | |

The 109 are the counter's turn at the header, `A:1[1]11` and
`A:1000[1]0101` going to `B`, on tapes whose right side is not a digit
string. That's garbage that `C1 -> 0RD` eats and `C0 -> 1LA` writes back.
The left side automaton can't tell a real header (`11` with aligned
digits) from a `1` in the garbage. A refinement that reads the header's
alignment, or a 1s count weighted by position, is the next try [open].

## T2 `---0LB_1RC0LC_1LA0RD_1LB1RD` (A): translated cyclers behind an exponential counter transient [ran] [Lean decided]

**Update.** [The proof in §22 of 4x2-gliders2.md](4x2-gliders2.md#22-t2-by-a-nine-state-weight-on-the-return-lean-decided) handles a whole counter scan by length and uses a nine-state weight on paired returns.

evtc finds 390 patterns. The short ones are `B:.*[0]1`, `B:[0]0.*`,
`C:.*1[1]`, `D:.*0[0]`, `A:[1]1.*` and `C:1[0].*`. Long right-moving ones
like `B:.*110101101[1]1` follow. The slowest halt over random starts is
only 328 steps. But 15 of 3,000 random starts were unresolved at 200,000
steps (U-s 8, U-l 2, U-- 5).

One of them (`D:1010 (01)^3 0010 (01)^3 1[0]110101110 1^5 ...`) is a
counter on the garbage. Records come at 12,733, 31,235, 49,737, 123,507
and 197,277, ratios alternating near 2.5 and 1.6. Each record leaves
`(101)^k` one block longer and eats one cell of a `1^j` run ahead
(`(101)^8 010 1^7` to `(101)^9 110 1^6` and so on). Once the garbage is
used up, by 1.5 million steps, the run is a right-moving translated cycler
at 2 cells per 32 steps that lays down `0110110 (101)^3` (head at 14,900).

So T2's non-halting runs are translated cyclers, as far as seen. The
transients include counters whose length is exponential in a run of 1s
in the garbage. A rank has to carry that counter's value, which is why the
leftovers are many: 358 with both frontiers exempt. They are `A1L` at right
`1001`/`001`, with left words `110`, `10`, `11010`. Not promising for a
cheap tool.

## T8 `---1LB_1RC1LD_1RD0RB_0LA0LB` (AT): a zigzag crawler rewriting into blocks [ran]

A narrow zigzag drifts and rewrites the tape into `(1011)^k`,
`(01)^k 00` and `1^5 0111 0` blocks. evtc has 23 patterns, all short
cyclers (`B:1[1]0.*`, `C:.*0101[0]`, ...). Nothing grows. Leftovers number
29 with both frontiers exempt. They sit at right `1001`, `0101` and `111`
(`C:101[0]...`, `A:...[1]0101`): the crawler's turns over the rewritten
blocks, the same kind as T4's. A refinement by the block period (4) is the
cheap try. Not run.

## T17 `1LA0LB_0LC---_0RA1RD_1LD0RC` (T): T18's sibling, crawler to translated cyclers [ran]

T17 shares its A and B rows with T18. It escapes as `A:[0].*` (left,
writing 1s) or `D:[0].*` (`D0 -> 1LD`, left), or as a right translated
cycler (`D:.*1[0]`, `D:.*[1]1`, `C:.*0[1]`). Crawler transients last at
most 769 steps over random starts. Leftovers number 76 with both frontiers
exempt. They are `B0L` at right `01`, `0111` or `00111`, with left words
`10`, `100`, `101`, `1010`. This is T18's picture with more junk: the
crawl over a stretch the side automata saturate on.

## T27 `1LB---_1RC1LD_0RD0RC_1LA0LB` (N): crawler, left then right [ran]

evtc has 104 patterns (`C:.*0[0]`, `C:.*1[1]1`, `D:.*00[0]`, ...). The
transient crawls left and then right, rewriting into `(1100)^k`, `1^k` and
`(01)^k`. Leftovers number 733 with both frontiers exempt, over many right
states (`A:11000[0]1101 -> B`). Too spread out for a one-word exemption.

## T14 `0LB---_0RC0LC_1LA0RD_0RB1RD` (A), drifting bouncer [Lean, decided]

**Update.** [The proof in §19 of 4x2-zigzags.md](4x2-zigzags.md#19-t14-by-stripping-1000-blocks-lean-decided)
works directly on right-end visits. It covers the span-8 starts below
and arbitrary suffixes beyond the bouncer.

The exempt audit over evtc fails at `D:11110[0]`. From there the run is a
bouncer that drifts right. Its body `(1000)^k` (or `(0001)^k`) grows. A
head block of about ten cells cycles through `1^6`, `11 0^4 11` and
`11 0^8 1` as the left end advances 4 cells every three sweeps, and the
right end advances 8. Records grow quadratically (39 at 605, 79 at 2,047,
111 at 3,941).

`utmost rank`'s own learnt set (patched-2, 18x50) holds that bouncer.
Over it, **the right frontier exempt alone ranks**: `--sweep`, 16 levels,
0.95 s, with every exempt start up to span 6 halting or entering the set
(both frontiers: 14 levels, 0.79 s). Neither frontier alone, nor none, ranks
(left 9 levels, none 11 levels, about 5 s each).

That is the hE group's standard, the same span-6 audit as
`4x2-noclosed-exempt.tsv`. T14 was marked `noclosed` in
`4x2-aside-exempt.tsv` (evtc only) and never tried over a learnt set. The
caveat is span 7. At span 7 or 8 no candidate set settles every start,
and the survey shows why. `A:110110[0]` (span 7) runs a second bouncer:
the `(0001)^k` body eats into a `(0011)^j` region on its right
(`0^200 1^6 (0001)^66 00[0] (0011)^32`), and `A: 1^6 [0]` leaves
`(1100)^35` behind. The learnt set lacks that one. A run that never
enters the set has to cross the exempt frontier infinitely often, so with
this set hE is false as it stands.

**Correction, span 7.** With `--max-span 7` the learnt set (17x50) settles
every start up to span 7, `A:110110[0]` included, and the right-exempt
rank goes through as before: 16 levels in 0.78 s, with the exempt audit
to span 7 passing (256 starts: 100 halt, 156 enter). So the two runs above
are one bouncer, and the learnt set holds it in some of its phases. At
span 8 no candidate settles, even with `--splits 16` or `--max-states
200`.

The span-8 starts that escape (`A:1111000[0]`, `A:110110[0]0`) run the
same bouncer. It has four head-block forms, `1^6`, `11 0^4 1`, `11 0^8`
and `1^4 0^4`, in front of `(1000)^n` or `(0001)^n`. Its sweeps rewrite
the body through `(1001)`, `(0110)`, `(1100)` and `(0011)`. A learnt set
covers some (form, residue) pairs and not others.

Two cheap tries fail. `noclosed/bclosed.py` (blocks
`0001 1000 0011 1001 1100 0110`, span-7 seeds) gives 1,573 patterns that
don't close, and `complete.py` didn't finish on them in 300 s. The way
through is a bouncer closed set written from the orbit by hand: the four
head forms times the body encodings, with `(1000)*` and its rotations as
the body [open]. With that set, T14 should be an `hE` machine with the
right frontier, as the learnt-set rank shows. Promising.

## T15 `0LB---_1RC0LC_0RD0LA_1LA0RC` (A): a binary counter growing left [ran]

From `B:1[0]`, an engine of about four cells at the right end drives a
binary counter that grows left. The body is `(01)^k 001`, and records
come at 7, 15, 47, 113, 247, 517, 1,056 (doubling, one digit pair per
record). The learnt set (patched-5, 117x69) holds the counter and passes
the span-6 audit. But the rank with both frontiers exempt leaves 7,487
after 43 levels (40 s). The leftovers are spread over garbage tapes:
`C0R`, `A0L` and `B1L` at left `1110000`, `110010`, right `0011001` and so
on. A counter wants digit values, as T10 does. This is the h6 and
bincounter lanes' kind of machine: an `(01)`-pair binary counter.

## T23 `1LB---_1LC0RC_0RD0LA_0RC1RB` and T22 `1LB---_1LC0RC_0RD0LA_0RB1RB` (N, T): garbage-eating zigzags [read, ran]

T23 is `4x2-noclosed.md` §7. Its learnt set (16x5 or 17x5) passes the
audit. The sweep leaves 36 to 40 under every variant tried there, and 87
`B1R` plus 68 `D0R` here with both frontiers exempt (17 levels, 20 s).
What a rank lacks is a garbage measure that the sweeps leave alone. The
zigzag `A:1^a[0]0^b1 -> ... -> A:1^(a-1)[0]0^(b+1)1` eats a run of 1s
one cell every three steps, and `3·(1s left) + head + (1s right)` falls on
it but rises on the right sweep over `110`. The non-halting run is the
bouncer `C: (010)^k 0[1] (110)^j 1` (T22's survey shows the same body).
T22 differs only at `D0` (`0RB` for `0RC`); its leftovers number 78 with
both frontiers exempt (learnt set). The same family, and one measure
would serve both.

## T13 `0LB---_0LC0RD_1LD1LB_1RB1LA` (N): the clean `(10)^k` bouncer [read]

`4x2-bounce.md` §1, §7, `4x2-guess.md` and `4x2-bouncers.md` §5 cover it.
The learnt set (44x6) settles every start up to span 9. The right sweep
complements the alternating stretch it crosses. Walls, meaning adjacent
equal cells, are eaten about one a bounce. A wall count plus a radius-1
potential is non-increasing at every interior step: the first LP level,
strict on 1,432 of 3,166. Below it nothing is found. The 1,734 leftovers
are left sweeps over `(10)*`, the four-step zigzag `A0 B0 C0 D1`, and
short garbage. Token sides leave 989 or more (movers2), 304 here with the
learnt set and both frontiers exempt. The bounce-as-a-step Lean family
(`4x2-bounce.md` §2, §7) is the direct route, and it isn't started.

## T12 `0LB---_0LC0RC_0RD1LA_1RB0RD` and T11 `0LB---_0LC0RC_0RD1LA_1RB0RB` (A): a long glider; T12 now reduces to `hE` [ran]

The two differ only at `D1` (`0RD` against `0RB`). Their non-halting runs
are three kinds of translated cycler. Among 3,000 random starts of span
up to 40 (`tckinds.py`, 60,000 steps):

| | T12 | T11 |
|---|---|---|
| halt | 1,520 | 1,541 |
| left cycler, period 6 (`B:01[0].*`) | 1,094 | 1,097 |
| right cycler, period 75 / 87 | 289 | 288 |
| long glider from `C:111001111[0]`, period 381 / 429, shift 11 | 97 | 74 |

evtc's set holds the first two kinds: 75 or 87 right patterns, one per
step of the period, and the left one. It misses the long glider, so any
rank with the right frontier exempt has a false `hE`: the glider's start
`C:111001111[0]` is a right-frontier configuration that never enters
evtc's set. The glider lays down `(10001 0^6)^k` behind it. Its front,
about 30 cells, carries `(1000)^3`, `0001 0^5 (100)^5` and the like.

**The near misses (movers2's 22 and 41).** Over the learnt set, token
sides leave 22 (T12) and 41 (T11) transitions. They're all one right-going
zigzag. `B0L`, `C0R` and `D0R` steps cross `(01)^k` and `1(01)^k` with the
left word ending `1 0^j`, `j <= 3` (`B:101110[0]0101`, `D:1101000[0]0101`,
`A:11101[0]101`). Traced, they reach the right frontier in about a dozen
steps, or halt (`A:11101[0]101` halts in 23). So the transitions the
token rank can't order are the ones that run into the right frontier. Each
machine ranks at once when that frontier is exempt: learnt set and tokens
in 0.6 to 0.9 s, evtc and tokens on T12 in 26 s with 37 levels. But all of
these have the glider-less sets, so their `hE` is false. The span-10 audit
says so: the learnt sets settle nothing at span 10, and evtc's exempt
audit meets `C:111001111[0]`.

**With the glider in the closed set** (`triage/addtc.py`, evtc plus the
glider's 381 or 429 patterns, `sets/<spec>.g`, 462 or 522 patterns):

- **T12 ranks with the right frontier exempt.** Plain `--sweep`, 73
  levels, 177x92 side states, about 296 s on one thread, reproduced twice.
  The audit to span 10 passes: 1,280 starts in the set, 10,180 halt and
  11,068 enter, the longest in 511 steps. Of the 2,048 exempt starts up to
  span 10, 1,198 halt and 850 enter. So **T12 is a member of the `hE`
  group** with the right frontier: `hE` here says every right-frontier
  configuration halts or enters the evtc+glider set. `--certs-out` writes
  nothing for an exempt rank (`rank_cmd.rs` line 1413), so the record is
  the command:
  `utmost rank 0LB---_0LC0RC_0RD1LA_1RB0RD --closed @sets/0LB---_0LC0RC_0RD1LA_1RB0RD.g --sweep --threads 1 --exempt 'ABCD:.*[0]' --max-span 10 --time-limit 450`.
- **T11 doesn't, yet.** Same setup: 65 levels and 1,530 left at 450 s,
  with the search still going. The leftovers are `B0L` 650, `D1R` 570
  (`A:11[0]1011`, `A:110001[0]1011`). Token sides over the glider set
  (296x111) are too slow, giving 11 levels in 300 s. The next try is the
  same run with a longer limit on jobe [open].

## The block bouncers T3, T16, T25, T26 and the BCU T21 (N) [read, ran]

Every non-halting run from random cells becomes one clean bouncer that
grows at both ends (`survey-L8.txt`, and `4x2-bounce.md` §5-6 for the
blocks):

| # | machine | the bouncer after 50,000 steps | block |
|---|---|---|---|
| T3 | `---0LB_1RC0LC_1RD1LD_1LA0RB` | `A: (11110)^39 1^4 [1] (10100)^24 101` | `00101` |
| T16 | `0LB---_1RC0LC_0RD0RA_1LA1RB` | `B: (101110)^33 101[1]0 (110101)^10 1101` | `011101` |
| T25 | `1LB---_1RC0LB_1LD0RB_1LA0LC` | `C:0 (01)^148 [1] (01)^71` | `01` |
| T26 | `1LB---_1RC0RB_1LD1LC_1RB0LA` | `B: (1000)^15 100[1] (1101)^63` | `0111` |
| T21 | `1LB---_0RC0LD_0RD1RC_1LA0LB` | `C:0110011[1]1001100 1^4 0^8 1^4` | binary counter |

The learnt sets settle the small starts. With both frontiers exempt,
`--sweep` leaves T3 1,138, T16 358 (100 levels), T25 1,867, T26 1,917 and
T21 717. The bounce lane's stretch automata (`bdom.py`) are right in kind
for the alternating bouncers. But for the long blocks the product with
the learnt sides is too big: 10^4 to 10^6 left for `b00101`, `b011101` and
`b0111`.

T25 is the one alternating machine here. Its sibling
`1LB---_1RC0LB_1LD0RB_0LA0LC` differs only at `D0` (`0LA` for `1LA`). That
sibling ranks with `1.3.f` in 27 s and is in `BounceBatch`. T25 itself
leaves 9,544 with `1.3.f` and more with `1.2.f` (60 s each, run here). Its
leftovers are garbage-side (`B0R`, `B1L`, `D1L` at right `11001`,
`001001`, `00111`). So `D0 -> 1LA` changes how the garbage gets eaten, and
the alternating stretch reader doesn't see that.

T21 is the BCU, from the blank tape a binary counter that gains a cell per
doubling of time (`4x2-span.md`). It wants `2^i` digit weights, as the
counters lane's digit patterns give: 836 left at 150 s in
`4x2-bounce.md` §7.

## T6 `---1LB_1LA0LC_1RD0LC_0RC0LA` and T7 `---1LB_1LA1RC_1RD0LC_0RC0LA` (AT): M6, M7 [read, ran]

These are `4x2-gliders.md`'s M6 and M7. Each ranks with both frontiers
exempt over evtc in 0.01 s. But evtc lacks their gliders, so `hE` is false
for that set. M6 has a two-parameter glider family, and M7's glider set
is a regular set of 1,861 patterns. The gliders lane's notes are the
reference for them. T12's route above applies too: glider patterns joined
to evtc, then the frontier-exempt rank over the union. Its cost is the
side automata the glider patterns bring.

## Learnt closed sets: six of the 27 rank with the right frontier exempt [ran]

The first pass (`rk-both.txt`) ranked over evtc's set wherever evtc found
patterns. `utmost rank`'s own learnt set (`CLOSED=learnt`, span-6 audit,
`--sweep`, 30 s, one thread; `triage/lrnall.sh`, `lrnaudit.sh`,
`lrn-both.txt`, `lrn-audit.txt`) does better on six of them. Each ranks
with **the right frontier alone exempt**:

| # | machine | right exempt | both | left | span 8 / 10 |
|---|---|---|---|---|---|
| T9 | `0LA1LB_0LC---_1LA0RD_1RC0RC` | rank, 4 levels, 0.02 s | rank | no | both-exempt rank at span 8; at span 10 no learnt set settles every start |
| T2 | `---0LB_1RC0LC_1LA0RD_1LB1RD` | rank, 18 levels, 5.5 s | rank, 5.5 s | no | no learnt set settles span 8 |
| T20 | `1LA0RB_1LC1RA_0LD---_1LA0LC` | rank, 12 levels, 1.2 s | rank | no | the span-8 learnt set is a different, broad one; no rank in 16 s |
| T19 | `1LA0RB_1LC1RA_0LD---_0RA0LC` | rank, 17 levels, 3.5 s | rank | no | the same |
| T24 | `1LB---_1LC0RD_0LB1LA_1RB0RB` | rank, 26 levels, 13.5 s | rank | no | the span-8 set leaves 34 levels' worth at 61 s |
| T12 | `0LB---_0LC0RC_0RD1LA_1RB0RD` | rank, 0.7 s | rank | | `hE` false for this set (the glider); see above for the evtc+glider rank |

With T14 (right exempt, learnt set, span 7), that makes seven of the 27
that rank once the right frontier is exempt. This is the standard of
`4x2-noclosed-exempt.tsv`: a learnt set, a span-6 audit and a
frontier-exempt rank.

How much it's worth depends on `hE`. `hE` says every right-frontier
configuration halts or enters *this* closed set. A learnt set is built
from the span-6 starts, so it is a smaller net than evtc's (translated
cyclers from 400 random starts up to span 10). T12 shows the risk: its
learnt-set rank exists and its `hE` is false, because the long glider
starts at span 10 and lies outside the set. For T2 and T9 no learnt set
settles every start at span 8 or 10. So the next check on each is whether
its learnt set holds every translated cycler evtc and `tckinds.py` see, at
spans 8 to 40. One way is `closed_line.py` to read the set back and a
membership test of the long runs' tails. Another is evtc's patterns joined
as `--closed` plus `--refine` toward the learnt set's sides. T9, T19, T20
and T24 are the cleanest: translated cyclers only, short transients.

## Families, most promising first

| family | machines | where it stands | next step |
|---|---|---|---|
| 1. one long glider missing from the closed set | **T12**, T11, T6 (M6), T7 (M7) | T12 ranks with the right frontier exempt over evtc plus its 381-step glider, audited to span 10. T11 is the same at 450 s with 1,530 left. M6 and M7 belong to the gliders lane. | T11, the same run longer on jobe; T12 to main's `hE` list |
| 2. translated cyclers only, short transients; the learnt set ranks with the right frontier exempt | T9, T19, T20, T24, T2 | span-6 standard met (table above); evtc's set leaves 23 to 358 | check that each learnt set holds the long cyclers (`hE`'s premise); T2's counter transients make it the weakest |
| 3. a drifting bouncer the learnt set half holds | T14 | right-exempt rank over the span-7 learnt set; span 8 escapes (other head-block phases) | a hand closed set: four head forms times the `(1000)` body's rotations |
| 4. binary counters | T10, T15, T21 (BCU) | T10's hand closed set (counter plus sentinel) settles span 10, and 109 are left at the header turn on garbage; T15 7,487 over the learnt set; T21 836 | T10: a level that tells a real header from garbage (a refinement on alignment, or a positional 1s count); T15 and T21: digit-value levels (H5's LP, the h6 and bincounter lanes) |
| 5. crawlers whose leftovers sit at one right word | T1, T4, T5, T8, T17, T18, T27 | 4 to 733 left over evtc with both frontiers exempt, and the learnt set doesn't rank either; zero runs or rewritten blocks the sides saturate on; exempting the end word moves the leftovers one word in | a side automaton that reads the run or block (length mod the cycler's shift, the block period 4 for T4 and T8); token sides with gaps counted (`G > 1`) |
| 6. garbage-eating bouncers | T13, T22, T23 | the closed set is fine; a rank needs a garbage measure that the sweeps leave alone (`4x2-bounce.md`, `4x2-noclosed.md` §7) | the bounce-as-a-step Lean family |
| 7. block bouncers | T3, T16, T25, T26 | stretch automata are right in kind, but the product with the learnt sides is too big; T25's alternating sibling is in `BounceBatch`, and T25 isn't (9,544 with `1.3.f`) | smaller block readers, or the bounce-as-a-step route |

Nothing closed outright, so no batch from this lane. No Collatz-like
behaviour: every one of the 27 is a translated cycler, a glider, a
bouncer or a binary counter, as far as the traces and surveys reach.
