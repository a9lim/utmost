# Near-miss tables and their one- and two-edit neighbours

Started 2026-12-28. The question: does a one- or two-entry edit of a table
that came close at an open cell (`(12, 2)`, `(7, 3)`, `(4, 4)`, `(3, 7)`,
`(2, 12)`) run a known universal system on some encoding? The lesson behind
it is the `(4, 5)`: `T45a'` of [`grill/system-4x5.md`](grill/system-4x5.md)
was one digit swap from haskallcurry's machine ([`4x5-machine.md`](4x5-machine.md)).

Marks: **[ran]** run here (scripts under
[`scripts/nearmiss/`](scripts/nearmiss/)), **[hand]** argued by hand,
**[open]** not settled, **[dead]** tried and closed, with where it broke.

## Log

### 0. The bench **[ran]**

Scripts in [`scripts/nearmiss/`](scripts/nearmiss/):

- `tmcore.c` (through `tm.py`, ctypes): a run loop that stops at the turn,
  at a given cell (the arrival of the command at the queue), at a halt, or
  at a step budget.
- `layouts.py`: the two layouts of the `(7, 3)` and `(3, 7)` near misses
  (`FOLD`'s, and the `(3, 8)`'s without `W`), as an encoder from a program
  and a raw queue word and a decoder at every turn. The command is not taken
  from the register but read off the machine: the state that first stands
  on the separator (`(7, 3)`) or the gate (`(3, 7)`). So an edit to the
  register's entries shows up as a changed command stream, not as a
  mismatch.
- `infer.py`: reads the queue system off the records `(command, queue,
  queue at the next turn)` as a local rule table, `key -> (drop j, new
  front W, append V)` with `q' = W + q[j:] + V`. Keys from coarse to fine:
  `(command, first cell)`, `(command, first two cells)`, and both with the
  parity of the count of every symbol (which the parity queue needs). The
  first key under which every key has one consistent rule is used. Halts
  and runaways are keyed the same way.
- `refs.py`: reference systems on raw cells, the parents' rule tables and
  three written down (`BQ`, `PQ`, `GT` on the `(7, 3)` cells, `BQfront` on
  the `(3, 7)` letters).
- `nbhd.py PARENT [--two]`: every one-entry edit (each entry to each other
  instruction or the halt; 882 for a 21-entry table), and with `--two` the
  pairs that put a halt in a halt-free table (one entry the halt, another
  anything: 17,640) or move the halt of a table that has one (840). Each
  neighbour is screened on 40 short instances (any loss of the layout drops
  it), then run on 300 instances of up to 60 commands; neighbours are
  grouped by the rule table they run, and each group is compared with every
  reference, up to swapping the commands and renaming the cells. `show.py`
  prints the groups that are *legit*: one halt entry, commands delivered,
  no runaway on a nonempty queue.

Check on the parents: every parent's rule table comes out as its note says
(`FOLD` and `G37` Grill Tag, `X37` the gated bit queue, `FH73` and `T37PQ`
the half-push parity queue with the parity in the key, `N1 M1 N0 M0` the
table of `after-14x2.md` 3.2, the gate family of `strict-chase.md` 4).
300 instances take 0.04 s a table.

### 1. `FOLD`, one edit **[ran]** **[dead]**

882 neighbours: 474 lose the layout on the screen, 408 survive in 110
groups. 13 groups are legit; every one of them is `FOLD`'s Grill Tag with
the halt on an entry that is in ordinary use: `(E, 2)` is `SF` (strict Grill
Tag), the others halt on every command 0 at a front `0`, or on a register
entry (`(C, 1)`, `(C, 2)`, `(D, 1)`, `(D, 2)`, a halt that depends on the
program and not the queue). As `recut-7x3.md` 4.2 found against Grill Tag,
and now against the bit queue and the parity queue too: no one-edit
neighbour of `FOLD` runs a known universal system with the halt on a rare
event.

### 2. No rare entry in the five halt-free parents **[ran]**

`scripts/nearmiss/rare.py PARENT`: for every entry, the shortest and the
longest queue (raw cells at the start of the command) of a command that
reads it, over 3,000 random instances, and again over the instances whose
delivered commands keep upstream's discipline for the parity queue (groups
of `k ≥ 1` pops, then the two half pushes of a push).

For `FH73`, `T37PQ`, `X37`, `FOLD` and `G37` every entry is read on queues
of length 0 to 2 and on queues of 24 cells or more, under the discipline
as well as without it. So in none of them is there an entry that a compiled
program would only meet near the empty queue, which is what a one-edit halt
would need. This is the `(7, 3)`/`(3, 7)` counterpart of
`12x2-2x12-ideas.md` section 2 for the `(12, 2)` tables.

### 3. `N1`, `N0`, `M1`: one edit, and every move of the halt **[ran]** **[dead]**

1,722 neighbours each (every entry to every other instruction, 860; the halt
moved to any other entry with its old entry made any instruction, 840).
200, 207 and 187 groups survive the layout; 73, 86 and 68 are legit (one
halt, commands as the parent's or all complemented, no runaway on a nonempty
queue). **No hit**: no legit group runs a reference system (`BQ`, `PQ`,
`GT`, `FOLD`, `FH73`) on every record with its halts on queues of at most
two cells. The groups at distance 0 from a universal system all halt on
most keys from the first command (halts on queues of 8 cells, the longest
initial word). The nearest real system is `N1` with `(E, 1) = 1RC`: the
plain bit queue with "delete a `0`" as the halt, which halts as soon as a
`0` reaches the front and is not the bit queue's compile (that deletes
zeros all the time).

*Process note.* The two-edit runs for the halt-free parents were on jobe
and were paused at a9's request before writing anything (their reports are
written at the end). `nbhd.py --out X.json` now also appends one line per
neighbour to `X.jsonl` as it goes and skips those already there on a
rerun.

### 4. The other halting parents, and the swaps **[ran]** **[dead]**

The same 1,722 neighbours for `M0`, `SF`, `SG37`, `D37`, `V37a`, `V37b` and
`Y37`, and for all ten halting parents the swaps of the `(4, 5)` kind (two
entries exchange their writes, their next states, or their whole
instructions; 431 a table). **No hit.**

- 79 to 125 legit groups a parent. Those within one key of a universal
  system all halt in ordinary use (on queues of 8 to 34 cells). The typical
  one is a parent of the gate family with its halt on another gate entry,
  which turns it into `X37` or `G37` with "command 1 at an open gate" or
  "command 0 at a closed gate" as the halt: the members of the family that
  `strict-chase.md` section 5 already sorts.
- The swap of the two appended letters (`(R0, _)` and `(R1, _)`), the
  analogue of the `(4, 5)`'s swap, maps the gate family onto itself:
  `V37b` becomes `V37a`'s system up to the names of the letters, `SG37` the
  same system with the letters exchanged, and so on, as section 5 of
  `strict-chase.md` says it must.
- One bug fixed on the way: on the `(3, 7)` layout a runaway from a queue
  of one raw cell (the gate alone, or a last letter) is the end of the
  queue, not a failure; counting it as one had hidden most `(3, 7)` groups
  from the legit list. The numbers above are from the rerun.

The brief's suggestion was to go to two edits only where one edit came
close. None did, so the 335,000-table two-edit neighbourhoods of the
halting parents were not run.

### 5. Halt-free parents: a halt and one more edit **[ran]** **[dead]**

On jobe (`nbhd.py P --two`, 18,102 neighbours a parent: each entry the halt
alone, or the halt and any one other entry changed).

| parent | survive the layout | groups | legit | hits |
|---|---:|---:|---:|---:|
| `FOLD` | see `out/` | 1,305 | 267 | 0 |
| `FH73` | | 1,198 | 255 | 0 |
| `T37PQ` | | 1,821 | 562 | 0 |

(`G37` and `X37` below when they finish.) Every legit group at distance 0
from a universal system halts in ordinary use, on queues as long as the
initial word. This repeats `recut-7x3.md` 4.3 (Grill Tag, two changes among
`FOLD`'s free entries) and `13x2.md` 6.6 (`FH73`'s layout, the parity
queue), now with any entry free and against all the reference systems at
once.

**Under upstream's discipline** (`discipline.py`): random command strings
can make a halt look ordinary when the programs that matter never reach
it. So the 255 and 562 legit groups of `FH73` and `T37PQ` were run again on
150 registers whose delivered commands are a cycle of groups `1^k 0 0`
(`k ≥ 1` pops, then the two half pushes of a push), from queues of words
`1` and `0 1` with an odd number of zeros. None keeps the parity queue on
every command and halts only on a queue of at most two cells; both parents
themselves pass (control). The swaps of both (253 and 71 legit groups):
the same, none.

`G37` and `X37`, the same 18,102 each: 1,401 and 1,373 groups, 460 and 448
legit, **no hit**. In particular the `(4, 5)` move on `X37`, the turn into
`R1` (`(A, _) = 0RC`) with `(R1, _)` as the halt, comes out as
`after-14x2.md` 2.1 says: the delete of the empty queue now halts, and so
does every append at an open gate, since that append is the other job of
`(R1, _)`. A third edit cannot move it: with three states the far end has
three blank entries (the turn, the append of `s`, the append of `t`), and
the state that reaches the blank after an open gate is the only thing that
tells the two appends apart **[hand]**.

Swaps of the halt-free parents with a halt anywhere (`--swaps`, 9,405 a
table, three edits): `FOLD` 881 groups / 117 legit, `FH73` 751 / 71, no
hit.

### 6. `(4, 4)`: `IPQ44`'s neighbours **[ran]** **[dead]**

`layouts.L44` is the layout of `scripts/lab54arch/ipq44.py` (the queue
left of `x^j` and the register, the turn on the right blank); on 300 random
registers and queues the table agrees with `ipq44.abstract_step` at all
9,382 turns. `IPQ44`'s system is not local (the push integrates the whole
queue), so its own reference is a lookup of its records, and a
fingerprint of the records groups the neighbours.

1,000 neighbours (one edit, and every move of the halt), 220 groups, 94
legit; 431 swaps, 59 groups, 17 legit. **No hit.** The groups that agree
with upstream's parity queue on every record halt on every push (on 6 to
12 keys where the parity queue goes on): they are tables whose push never
completes. No single edit removes the integration, as
`5x4-architectures.md` section 5 says: undoing it is the job of `PQ54`'s
difference states, a whole state more.

### 7. State merges **[ran]** **[dead]**

A way to free a whole row rather than one entry: send every transition
into state X to state Y (`merge.py`), so the table runs on one state fewer
and X's row is free for the halt. Over `FOLD`, `FH73`, `G37`, `X37`,
`T37PQ` (42 merges at `(7, 3)`, 6 at `(3, 7)`), 15, 13, 4, 4 and 4 keep
the layout; the ones whose records all agree with the parent's system
(`FOLD` `B → A`, `FH73` `B → A`, `G37` `C → B`, and the `E`/`F`/`G → C`
family) deliver a constant command stream: the merged carry state stops
the register's prefix XOR, so every trip brings the same command (or no
trip completes). Nothing there for `(6, 3)` or `(3, 6)`.

### 8. `(12, 2)`: the 22 halt-free tables **[ran]**

`layouts.L122` is the layout of the `(13, 2)` (`12x2.md` 0.2): pairs `1 b`
of ais523's register, the delimiter, the gap of ones, the marker and the
queue. The turn is a blank left of everything written so far (`tmcore`'s
moving-left mode: each command leaves a neutral pair `1 0` at the left
end), and the command is the state the reader leaves in (`U` push, `W`
pop). Two things the bench needed: programs in upstream's discipline
(every push after a pop; pushes back to back break most of the 22 tables,
which is fine since compiled programs never do it), and the decoder's
right edge taken from the initial word, not the head (the first version
cut the word's last cells and looked like a 3% disagreement with the
parity queue).

With that, all 22 tables run upstream's parity queue on every command of
300 instances (10,836 nonempty queues, or 10,733 for `T09`/`T19`, whose
first push takes a different route; all 24 entries read), and
`infer.py` reads it as `PQ` keyed by the parity of the zeros. A pop of the
empty queue leaves it empty, as `12x2.md` 0.2 says.

The neighbourhood is the union over the 22 tables of every halt and every
halt plus one more edit, deduplicated: 514,889 tables, run on jobe in six
shards (`nbhd.py T00 --two --union T00,...,T21 --shard i/6`, 120 full
instances each).

### 9. Every legit group that halts only near the empty queue, by eye **[hand]** **[dead]**

The hit test asks for agreement with a reference, which would miss a
neighbour that runs some other system with a good halt. So over every
output file, the legit groups whose halts all came on queues of at most
two cells, whatever their system:

- **Systems with no information in the queue.** Most of them (`FH73`
  swaps, `N1`/`N0`/`M1`/`M0` with `(D, 0) = 0RE`) never append, or append
  one fixed letter whatever the front says; several never halt at all in
  the 300 instances.
- **`X37` with `(B, 0) = ---`, `(B, 5) = 5RA`** (and `6RA`):
  `0RB1LA2LA5LA6LA3LA4LA_---1RB2RC5RB6RB5RA4RC_3LA2RC1RB5RC6RC5RA5LA`.
  The bit queue with "append on a front 1" turned into a delete, halting
  exactly when the queue empties. Only `1` is ever appended, so the zeros
  are finitely many and every run ends in a queue of ones that drains:
  decidable. `G37`'s matching group (`(B, 6) = 5RA`) is the same with the
  letters exchanged.
- **`FOLD` with `(E, 0) = ---`, `(F, 1) = 0RE`** (or `0LC`):
  `0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LG_2LG0RE0LA_0LA1LG2LG`.
  Grill Tag with command 1 on a front `0` looking one cell further:
  `0 0` deletes and appends `0 1`, `0 1` deletes, a lone `0` halts. Every
  append is the block `0 1`, so once the initial word is consumed the
  queue is `(0 1)^n` with the program's phase: a one-counter machine,
  decidable.
- **`IPQ44`'s 96 legit groups** were run against upstream's parity queue
  and `IPQ44`'s own integrating system record by record: 3 agree with the
  parity queue on all their records, and they halt on every push (queues
  up to 8 cells: the push never completes); 12 are `IPQ44` itself with an
  unread entry changed; the other 81 agree with neither.

So nothing at distance more than zero hides a universal system with a
rare halt either.

### 10. Spaced Grill Tag **[ran]**

Grill Tag universality here needs only spaced words (every `1` followed by
a `0`, `lean/Utmost/GrillTagSpaced.lean`), and random words are mostly not
spaced. So a neighbour that runs Grill Tag on spaced words and does
something else (or loses the layout) on the rest would be missed twice:
by the screen, and by the comparison. Three checks, with both polarities
of the cells (every `a` followed by `b`, `(a, b)` = raw `(1, 2)`, `(2, 1)`
at `(7, 3)` and `(s, t)`, `(t, s)` at `(3, 7)`):

- **Rare entries on spaced runs:** for `FOLD` and `G37`, over 2,000 spaced
  instances, all 21 entries are read on queues longer than four cells.
  Spacedness does not make any entry rare.
- **The legit groups, again on spaced runs** (`spaced.py`): `FOLD`'s
  one-edit, two-edit and swap groups and `SF`'s (13 + 267 + 117 + 109 + 15)
  against `FOLD`'s own system on 200 spaced instances, and `G37`'s and
  `SG37`'s (460 + 275 + 121 + 13) against `G37`'s: none agrees on every
  record with its halts near the empty queue (both parents pass, as the
  control).
- **The neighbourhoods rerun with spaced instances only**
  (`nbhd.py P --spaced a,b`, screen and full run alike): one edit, `FOLD`
  160 groups / 8 legit, `G37` 117 / 12, no hit.

### 11. The bit queue on Valid words **[ran]** **[dead]**

The same gap for the bit queue: `lean/Utmost/BitQueue.lean` needs only
`Valid` queues (words `1` and `0 1`). At `(3, 7)` the letters make every
queue Valid, but at `(7, 3)` random raw words are not. `valid.py` reruns
every legit group of the fifteen `(7, 3)` output files (`FOLD`, `FH73`,
`N1`, `M1`, `N0`, `M0`, `SF`: one edit, two edits, swaps) on 200 Valid
instances in both cell polarities, and compares every record with the bit
queue in both command polarities. None runs it with halts only near the
empty queue. The control is `N1` with `(E, 1) = 1RC`, which agrees with
the bit queue on all 1,650 Valid records and fails only on its halts (up
to 77 cells).

**Result [ran] [dead]:** 514,889 neighbours, 10,687 groups (counted per
shard), 3,694 legit, **no hit**. The legit groups nearest the parity queue
(no differing key, 3 to 5 keys where they halt and it runs) put the halt
on `(I, 1)` of `12x2.md`'s names (the parity walk's look after a zero),
with a second edit on the push's exit or the pop, and they halt on the
first push of a seven-cell queue in every instance that gets there:
ordinary use. The 257 legit groups whose halts all came at two cells or
fewer were rerun against the parity queue record by record: 254 never
halt, 3 halt only on the empty queue, and all 257 differ from the parity
queue on more than 5% of their records (the 3 are tables that only
delete). So at `(12, 2)`, on this layout, the halt plus any one other
change does not give the parity queue with a halt where it belongs, which
is what `12x2.md` section 1's count says (the empty test needs two
entries, `P0` and `P1`, and the 24 are all jobs).

**Two edits on spaced instances, and the parity queue on disciplined
programs [ran] [dead].** The two gaps above also hold for the screen, so
the two-edit neighbourhoods were rerun with only spaced instances (screen
and full run) and with only disciplined programs (`nbhd.py P --two
--discipline`: registers whose delivered cycle is `1^k 0 0` groups on the
parent, queues with an odd number of zeros), on jobe:

| run | groups | legit | hits | legit halting only at ≤ 2 cells |
|---|---:|---:|---:|---:|
| `FOLD`, spaced `(1, 2)` | 1,462 | 260 | 0 | 0 |
| `FOLD`, spaced `(2, 1)` | 1,774 | 287 | 0 | 2 |
| `G37`, spaced `(s, t)` | 1,831 | 609 | 0 | 9 |
| `G37`, spaced `(t, s)` | 1,761 | 638 | 0 | 5 |
| `FH73`, disciplined | 1,052 | 241 | 0 | 0 |
| `T37PQ`, disciplined | 1,887 | 640 | 0 | 0 |

The short-halt groups are the ones of section 9 again (`FOLD` with
`(E, 0) = ---`, `(F, 1) = 0RE` or `0RG`; `G37` with `(B, 0) = ---`), plus
`G37` with `(C, 0) = ---` and `(C, 4) = 4LA` or `6RB`, where command 1 on
an open gate `T` no longer appends `s` (nothing, or `t`): only `t` is ever
appended, so the queue loses its information as with the others. The
disciplined parity-queue neighbours nearest `FH73`/`T37PQ` halt on every
instance, on queues of 15 to 27 cells.

One thing learned on the way: at `(3, 7)` spacedness is nearly automatic,
since the letter `t` is the pair of bits, so the `G37` spaced reruns
restrict the letters rather than the Grill Tag words and add little; the
`(7, 3)` ones are the real check.

## Summary

No one- or two-entry edit of the near-miss tables at `(12, 2)`, `(7, 3)`,
`(4, 4)` or `(3, 7)` runs Grill Tag (plain or spaced), the bit queue
(on any or on Valid words) or the parity queue (on any or on disciplined
programs) with a halt only near the empty queue. Every neighbour that keeps
one of those systems exactly halts in ordinary use, and every neighbour
whose halts are all near the empty queue runs a system whose queue loses
its information (decidable by the arguments in section 9). `(2, 12)` has no
near-miss table to edit (`after-2x13.md` 4, `grill/recut-2x12.md`: every
design is two entries short). 2-tag and bi-tag were not run as references:
on the two- and four-letter queues of these layouts a single fixed tag
system with the register's commands ignored is not a known universal one,
so that comparison would be empty **[hand]**.

Open, not run: the full two-edit neighbourhoods of the halting parents
(`N1`, ..., `Y37`; about 400k each), since nothing in their one-edit
neighbourhoods came close; swaps at `(12, 2)`; and three-edit
neighbourhoods anywhere.
