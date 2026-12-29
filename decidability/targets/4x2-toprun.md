# (4, 2): groups T and AT, the visits on tails (2026-12-28)

The 81 holes of groups T (23) and AT (58) in `../data/4x2-holes-groups.tsv`:
83 open sides of `../data/4x2-tailsfree-pass.tsv`, less the 25 of
`../data/4x2-lex-pass.tsv`. Each passes the walk family's W and A with the
tails left free; what it lacks is that a visit on a tail ends. The starting
point is `4x2-rounds.md` sections 7 to 9 (ExtentLex, what is left of its
111 sides) and its untested idea, a top-run component. Scratch is in the
session scratchpad, `toprun/` (`sides.tsv`: machine, side, group).

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Log

### 1. Learnt classes labelled by growth: the precision the table lacked [ran]

On `---0LB_1LA0LC_1RC0RD_1LB1RC` L (real growth 0 before a later sub-visit
on 400 tails, `classify.py`), Extent fails at every K with "a sub-visit
after unbounded growth": `A:101|1 -> B:010|1`, because `A` on `1 X` visits
`B` on `X` and, back in `D`, `B` again on what that left, so in the table
the growth of `A` is at least twice that of `B`, and `B`'s at least `A`'s
(through `B` on `0 Y`, which visits `A` on `Y`): any positive growth on the
cycle compounds to the cap. Really `B` on `0 1 ...` comes back in `D` with
growth 0 or 1, and when 1, the second `B` does not grow. A hand class
automaton ("all 1s" against "has a 0") does not separate them.

`learn_dfa` labels a suffix by the states its visits come back in, not by
how much they grow. With the label (return state, growth) for each
left-entered state (`glearn.py`, scratch; otherwise RPNI as in
`extcert.learn_dfa`), 300 sampled tails, depth 1: 23 classes, and
**Extent's own check passes at K = 3, sim 3**, no weights, no second
stratum. So on this side the obstacle was only that the classes did not
see growth.

Over all 83 sides, depth 1 only (labels of the visits on the suffix, not of
the words they leave), K = 3 and 5, sim 3 and 0, weights none, 0s or 1s,
6 s a candidate (`gsweep.py`, 10 minutes on the Mac, 6 processes): **5
sides, 4 machines** pass Extent's own check:

| side | classes | K | sim |
|---|---|---|---|
| `---0LB_1LA0LC_1RC0RD_1LB1RC` L and R | 23, 17 | 3 | 3 |
| `0LA0RB_0RC0RD_1RB1LA_1LB---` R | 9 | 3 | 3 |
| `0LA0RB_0RC1LA_1RB0RD_1LC---` R | 9 | 3 | 3 |
| `1LA0RB_0RC0RA_0LD1RB_1LC---` R (real growth 7) | 31 | 3 | 3 |

The failures: on 40-odd sides every candidate times out (the learnt DFAs
have 50 to 85 classes, and extcert's table at K = 3 over 85 classes takes
more than 100 s), on most of the rest "not closed" or "a sub-visit after
unbounded growth". Coarser labels (growth capped at 2, at 1, sign only, or
none, which is `learn_dfa`) on `---0LB_0LC1LB_1LA0RD_1RD1RC` R give 77,
63, 52 classes and time out alike: the sampled tails are diverse, and
RPNI's greedy merge keeps many classes. Depth 2 (labels of the words left
too) gives 115 to 182 classes and is not closed on 300 tails.

### 2. What the visits on tails look like, by number [ran]

`gsurvey.py`: the first 300 tails of each of the 83 sides, every
left-entered state, visits that come back within 100,000 steps. Most
growth of a whole visit, most depth past the word's extent, most sub-visits
one cell makes: total growth 1 or 2 on 41 sides, 3 to 5 on 19, 6 to 36 on
23; a cell makes at most 2 sub-visits on 50 sides, 3 on 23, 4 to 6 on 10.
So most visits are carries (the word lengthens by a cell or two at its far
end) and the cell process is short.

### 3. Rank certificates over refined side automata (the N lane's route) [ran]

The N lane (`4x2-neither.md` section 3, on its branch) added
`utmost rank SPEC --refine PATTERN`: the closed set over the product of its
side automata and a pattern's, and a rank over that, an ordinary Mitm and
rank certificate that the class run takes as `certs=`, no new Lean. Copied
`src/rank_cmd.rs` from that worktree (the only file that differs) and built
it here. Patterns from the tails of each machine's T side (`rankpat.py`):
the commonest periodic top runs and periodic stretches of the first 300
tails, in tape order on the side the visits go to (`A:(rev b)*[.]` for L,
`A:[.](b)*` for R), alone and as a top run over a body.

First 12 machines, up to 10 patterns each, 15 s a pattern: **0 pass**,
every one "no rank found" at the time limit, among them
`---0LB_1LA0LC_1RC0RD_1LB1RC`, which section 1's classes decide. The N
lane's machines are bouncers over their input, where a rank counts sweeps;
here the rank would have to count the work left in a counter (a carry that
runs through a word the length of the counter), which a small weighted
automaton found by search does not. Not pursued further on the Mac.

The `utmost` binary used here was built from the N lane's `rank_cmd.rs`
on top of the search of 3f19bf2 (12-25), which loses ranks that the
search of e20d855 finds (counters that need a 3 x 3 level, ranks on a
later closed set); main restored the old search at 9ab8a9f. So the 0 of
12 is a result about the regressed search. The N lane's run of the old
search over all 282 holes on jobe covers the T and AT machines too.

### 4. In Lean: the four of section 1 [lean, kernel]

`docket4x2/growcert.py` is the generator (`learn`, the growth-labelled
RPNI; `--search`, `--emit`, `--proved`), `../data/4x2-grow-pass.tsv` the
pass list (one side a machine, extcert's eight columns), and
`../data/4x2-grow-proved.tsv` the theorems for the next fold-in. The
certificates are plain Extent certificates (`Generated.ExtentGrow.Part<p>`,
`Utmost.Extent.decide`, `Extent.decided`), so nothing new in Lean and no
chunk invalidated. `lake build ExtentGrowBatch`: 2 parts, 10 s and 18 s on
the Mac. `#print axioms` on `g1_decided` to `g4_decided`: `propext`,
`Quot.sound`.

### 5. Why learnt classes do not scale here: the growth congruence is not finite [ran]

`conv.py`, `conv2.py` (scratch): the growth-labelled RPNI on 100, 300,
1,000 and 3,000 sampled tails (length up to 60). On
`---1LB_1RC1LD_1RD0RC_1LB0LA` R: 23, 35, 60, 75 classes; on
`---0LB_0LC1LB_1LA0RD_1RD1RC` R: 40, 85, 144, 269. Labels of growth alone
(no return states, growth capped at 1 or 2) do no better (20, 36, 56, 76
and 20, 39, 61, 154). The class counts do not settle as the sample grows,
so "does the visit from q on this suffix grow" is not a regular property of
the suffix on these sides, or not one RPNI finds: classes precise enough
for the table's growth bounds do not exist at a size the table can carry.
The four of section 1 are the sides where they happened to.

Far-end classes (the last j cells exactly, j up to 4, times "a 0 has been
read" or the top cell; `fardfa.py`, `fartry.py`) on the first 16 open
sides, K 3 and 5, weights none, 1s, 0s: nothing; nearly every candidate
"a sub-visit after unbounded growth".

**What the second sub-visit really does** (`over.py`, scratch), on
`---1LB_1RC1LD_1RD0RC_1LB0LA` R (mirrored: `C` on `1 X` writes 0 and visits
`C` on `X`; back in `B` it visits `C` again on what that left; `D` is one
step). The overshoot of a sub-visit is the deepest cell it reaches less the
extent of its word. Over pairs of consecutive sub-visits of one cell on 300
tails: when the first stops short of the end (overshoot -16 to -2, growth
0) the second runs to the end and grows by 1; when the first reaches the
end and grows by 1, the second stops 8 to 11 cells short. The growth before
the second is at most 1, and the total of the two at most 1, but which of
the two grows depends on where the first stopped, a position the classes
would have to carry relative to the far end. That is the relation the
table loses: it composes the two bounds as if both could grow.

**Which order the second sub-visit descends in** (`orders.py`): over every
sub-visit that is not the first of its cell, on 200 tails of each of the 78
open sides, the word below against the parent's word. Shortlex from the far
end (extent, then cells from the deepest, 1 above 0: the word as a binary
number, deeper cells worth more) falls on every such sub-visit on 13 sides
and on more than 90% of them on 20 more; on the real counters it never
does (they count up). Shortlex from the top falls on every one on 9 sides.
So on many sides the visits are, in value, decrements of a binary number
written deepest-digit-last, which is a measure that no growth bound is
needed for; but it compares the second sub-visit's word with the parent's
shifted by a cell, which no finite table of top windows certifies.

### 6. Visits on tails that never end: words pushed ahead [ran, hand]

On `---1LB_1RC1LD_1RD0RC_1LB0LA` R (mirrored: `D` is one step, `D 0 Y = B 1 Y`
and `D 1 Y = A 0 Y`; `C 0 X` is `D X` then a cell rule; `C 1 X` writes 0
and visits `C` on `X`, and back in `B` visits `C` again on what that left),
`C 1101111 = B 11101111`. So `C` on `11101111`, which is a tail, writes 0
on its first cell and visits `C` on `1101111`, which comes back in `B`
leaving `11101111` below: the visit then makes a sub-visit from `C` on the
very word it started on, one cell further on, and so on for ever. The same
happens from `C` on `1^k` (it reaches `C` on `111` and then `C` on `111`
two cells on). These visits never end and never halt; Extent's table puts
the edge `C:1110111|1 -> C:1110111|1` (K = 7) in a cycle that no measure
crosses, because for one of its words it is a real infinite recursion.

`survey2.py` looks for this on 300 tails of each of the 78 open sides: a
visit that opens a sub-visit in the same state on the same word below as an
open ancestor visit (nested, so by determinism it repeats for ever). On 50
sides the only such words are the blank one or `1` (the escapes the walk
family knows: a state that runs off over blanks, or a short translated
cycler). On **28 sides** the pushed word is longer: 2 to 8 cells on 21, 9
to 19 on 7. On 4 of those 7 the longest pushed word grows with the
tails sampled (100, 300, 1000 tails: `---0LB_1LC0LC_1LA0RD_1RD1RC` R 8,
13, 18; `---0LB_1LC1LB_1LA0RD_1RD1RC` R 14, 19, 24, pushing `1101`,
`110110111`, `11011011110111`, ...; `0LA0LB_1LA0RC_1RD---_1RB0RB` R 8,
12, 16; `1LB---_0RC0LD_1RB0LA_0LB0LC` L 12, 18, 22, pushing `(01)^k`);
on the other 3 it stays at 9, 11 and 9 cells. A pushed word of length `w` is a translated cycler
whose window is `w` plus its shift, so extcert's window of 8 misses the
longer ones (with `WIN = 20` and `sim = 8` the two of
`---1LB_1RC1LD_1RD0RC_1LB0LA` R are found, and what is left there is
section 7), and on the 4 sides whose pushed words have no bound the walk
family's decider, which knows escapes only as a finite list of cyclers
over blanks, simulates for ever: on those sides V is false as the family
states it. They need either their other side or a decider that recognizes
a nested repeat (a visit from `(q, W)` inside a visit from `(q, W)`), which
is a finite test at run time but a new decider, and a V' that can certify
it on an abstract key, which needs the table to know that the sub-visit's
word equals its parent's.

### 7. What the later sub-visits descend in, once escapes are set aside [ran]

Same survey: for every sub-visit that is not the first of its cell, on
visits that come back, the word below against the parent's word. On
`---1LB_1RC1LD_1RD0RC_1LB0LA` R every one is shorter (462) or, with growth
1, the same length with a shorter top run of 1s (5): (ext, top run) in
lexicographic order is a measure for every real edge on 600 tails; the
table's failure at K = 8, sim 8 with "has a 0" classes is exactly there,
keys `C:11111111|2` calling `C:1111111x|2` after growth. That is the
top-run component of `4x2-rounds.md` section 8. Over the 78 sides, the
later sub-visits whose word is no shorter and whose top run (of 1s or of
0s) is no shorter: none on 9 sides, at most 10% on 17 more, 10 to 30% on
24, and more on 28, the real counters among them (`0LB---_1LC0RD_0LD1LA_0RB1RB` R: 3,800 of
11,000 grow by 1 to 3 cells).

### 8. Classes that are the tail language itself [ran]

Back on `---1LB_1RC1LD_1RD0RC_1LB0LA` R, the cycle of section 6 at K = 7
is spurious for a simpler reason: most of the words its keys stand for are
no tails. The tails, read from the far end, are `1^4k` and then runs of
`4j + 2` 1s between single 0s, a partial run, and any two cells on top:
mod-4 run lengths, with no 0 near the bottom. A reverse DFA for exactly
that language has 8 classes (`taildfa.py` finds the same one: rows of
membership of `e u` for every `e` of up to `d` cells, on lengths where 2000
and 4000 sampled tails agree, with the blank word alone and a dead class).
With it Extent passes at K = 9, sim 9 (cost 12,622, 804 keys), where has0
and DFA2 fail at every K up to 9. The simulated short words matter: with
sim 3 the same classes fail at K = 8, 9, 10.

So the earlier class learners asked the wrong question. RPNI labelled by
how visits come back (section 1, and `extcert.learn_dfa`) refines the tail
language by behaviour and never converges (section 5); k-testable classes
coarsen it. The tail language itself is often small: on 54 of the 78
open sides `taildfa.py` finds a DFA with no disagreement on the sample up
to length 14 (3 to 24 classes, most 3 to 6). Sweeping Extent and
ExtentLex over those, K in 5..13 and sim = K first (`tdsweep.py`):
11 sides pass, 10 machines (`---1LB_0LC1RD_1RC1LD_1LA0RB` on both sides),
8 of them with Extent at K = 9, sim 9 and no weights, one at K = 7, and
one (`---1LB_1RC1LD_0LA0RB_0LD0LC` L) only with ExtentLex and the 1s as
weight. The classes: 4 to 24. Everything else fails on the first
configurations with "a sub-visit after unbounded growth", mostly on DFAs
of 3 to 5 classes, read on short lengths (L = 5 to 13 where the samples
stop agreeing): there the tail language is close to every word, and the
classes add nothing to DFA2.

In Lean: first 10 machines, `Generated/ExtentTail/Part0..9`, 6.3 MB,
`lake build ExtentTailBatch` 2 min 40 s wall, 626 CPU-s, `[propext,
Quot.sound]` on every `_decided`. Superseded by section 9's batch.

### 9. A wider learner, the cycler window, smaller certificates [ran, lean, kernel]

- **Learner.** A word outside the sample's suffix closure has the dead row
  (the closure is closed under taking the tail), so the Nerode rows are
  needed only for sampled words: with that, 4000/8000 tails, L up to 22 and
  d up to 10 cost seconds. On the 67 sides left after section 8 this
  finds 3 more (`---0LB_1LC1RD_1LA0RD_1RB1RC` R, 9 classes;
  `0LA0RB_1LC0RA_0LD---_1RD1LB` L, 7; `1LB---_1LC0RD_1RD0LA_1LA1RB` L,
  14 classes at d = 7, where every d up to 6 gives rows that are no DFA:
  the top cells of its tails are free for longer). 18 sides still have no
  DFA that matches the sample up to d = 10; 49 have one and fail.
- **Window.** extcert's cycler window (WIN) was 20 for all of section 8.
  With the default 8 every pass but one still passes; the one,
  `1LB---_1LC0LB_1RD0LC_0RC1RA` L, has a visit that pushes a 9-cell word
  (section 6) and needs 20. The window is now a column of the pass list.
- **Kernel cost.** `0LA0RB_1LC0RA_0LD---_1RD1LB` L at K = 9, sim 9 (0.9
  MB, four translated cyclers of period 68) went past 55 GB of memory in
  6 minutes, with window 20 and again with 8 (killed at 31 GB). So the
  search now takes, after a pass, the smallest (K, sim) of
  (5, 3) ... (9, 7) that also passes, by cost: most sides pass at K = 5,
  sim 3 once the classes are the tail language, and that side at K = 5,
  sim 5 (cost 4,089 against 23,004). The 13 certificates come to 3.2 MB.
- **In Lean.** `lake build ExtentTailBatch` on the Mac: 1 min 44 s wall,
  383 CPU-s, at most 12 GB for one part, the slowest part 103 s.
  `#print axioms` on all 13 `Generated.ExtentTail.Part<p>.t<i>_decided`
  gives `[propext, Quot.sound]`. Rows: `data/4x2-tail-pass.tsv` (13),
  `data/4x2-tail-proved.tsv`.
- **The N lane.** None of the 30 machines of its `4x2-refine-proved.tsv`
  is a T or AT machine, so nothing here is proved twice.

### 10. What the 64 left lack [ran, hand]

`data/4x2-toprun-open.tsv` lists them, one side each (52 AT, 12 T), by
category:

- **a, 4 sides: visits that push a word of unbounded length** ahead of
  them (section 6): `---0LB_1LC0LC_1LA0RD_1RD1RC` R,
  `---0LB_1LC1LB_1LA0RD_1RD1RC` R, `0LA0LB_1LA0RC_1RD---_1RB0RB` R,
  `1LB---_0RC0LD_1RB0LA_0LB0LC` L. Those visits never end, and V as the
  walk family states it is false; they need a decider that recognizes a
  nested repeat (a visit from `(q, W)` inside a visit from `(q, W)`, W
  the whole word below, which is sound by determinism and finite to test
  at run time), and a V' that can certify it on an abstract key.
- **b, 2 sides: bouncers on short tails**: `0LB---_0RC0LD_1RB0LC_1LB1LA`
  L (`D` on `10101`) and `1LB---_1LC0RD_1RD0LA_1RB0RB` R (`D` on `1101`,
  `1101101`, ...) run to depth about 2,450 in 3,000,000 steps, the square
  root of time (the second leaves 1s behind it). Not cyclers; a bouncer
  escape would be new. Their other visits that run long are translated
  cyclers (depth 600,000 to 1,000,000 in the same time).
- **c, 17 sides: no regular tail language found** (Nerode rows up to d =
  14 on 8,000/16,000 tails; on two of them d = 9 and 10 give 36 classes
  that agree with the sample, and Extent finds them not closed). Some
  are sparse: on `0LB---_1LC0RD_0LD1LA_0RB1RB` R and
  `1LA1LB_0LC---_1LA0RD_0RC1RC` R there are 2 to 11 tails of each length,
  read from the far end `11 (0111)^a` with blocks turned to `1111` and a
  short top. There a visit on `1^k` writes the k 1s back with a 0 after
  every third (`B` on `1^11` gives `110111011110110`), a spreading
  transduction; iterated, the lengths of the parts are tied, which no
  DFA counts.
- **d, 41 sides: a tail DFA (3 to 33 classes, most 3 to 5), and Extent
  and ExtentLex fail with it**: "a sub-visit after unbounded growth" on
  24, the weight rising on a cycle on 4, a timeout at K = 9 and 11 on
  11, not closed on 2. On the small DFAs the tail language is nearly
  every word (L = 5 to 13 where the samples agree), so the classes add
  little and these are the real counters: a cell visits `X`, which
  grows by a count, then visits what that left. Section 7's survey has
  the measure such a side needs (ext then the top run, or the word's
  value read from the far end) on about 25 of them; neither is in any
  Lean family yet.

Collatz-like: none seen. The probes that would show one (the tail
languages, the visit functions on the first tails of the sparse sides,
the pushed words, the long visits) show counters, spreading transductions,
translated cyclers and bouncers; nothing that iterates an affine map on
residue classes, expanding on some and contracting on others.

The 17 of category d that timed out, rose in weight or were not closed
got a longer try on jobe (`longrun.py`: K = 9 to 13, sim up to K, the
tail DFA, with and without the 1s or the 0s as weights, windows 8 and 20,
300 s a configuration, 1,200 s a side, 8 processes): none passes. At
K = 9 and up the analysis of a 4-class DFA takes over 300 s on 6 sides;
where it finishes the verdict is the same as at K = 7 (unbounded growth
before a later sub-visit, the weight rising on a cycle, not closed).
