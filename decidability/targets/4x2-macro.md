# (4, 2): groups A and AT, the walk's macro steps (2026-12-28)

The 117 holes of groups A (59) and AT (58) of `../data/4x2-holes-groups.tsv`:
machines with a side where V passes and only the walk check A fails, left
after the bounds lane (`4x2-bounds.md`, "Where this leaves the group").
Each has exactly one A-failing side (`4x2-afail-holes.tsv`); for the AT
machines the other side is the one that passes with tails free.

Scratch (probes) is in the session scratchpad, `lane-macro/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Collatz watch

One line per machine whose round map has been looked at: the map, and
whether it is monotone (decidable) or Collatz-like.

None Collatz-like so far: every round map seen is monotone, or a counter.

- `---0LB_1RC1LA_1RD0LC_1RB1LC` R: from `C: 0^k 1`, `k -> 3k/2 + 2` on
  `k = 4 mod 6`, an exit on the other residues; applied at most once
  (section 1). Monotone.
- The same machine with a tail `Y` under the run: rounds start at
  `C: 0^2 1 (01)^m Y`, the 0-run eats the `(01)` blocks three zeros each,
  and the bounce writes about `3m/2` new ones, so `m -> ~3m/2` with the
  residue of the run mod 6 deciding whether the round goes on, halts,
  escapes or eats into `Y`. That is the shape of a 3/2 map, the closest
  thing to a Hydra seen here, but `|Y|` falls within every two rounds
  (`cleanmac2.py`, scratch: 400 walks, tails of 4 to 20 cells, at most 7
  rounds, no exception), so the orbit is cut off by `|Y|`. Monotone in
  `|Y|`; it is why the walks grow exponentially (section 7).
- `---0LB_1LC0LC_1RD1LA_1RC0LD` R: a 0-run eats `(010)` blocks (+4 zeros a
  block) and bounces to `(010)^m` at the bottom, where it consumes one
  `(011)` block of `Y = (011)^i`; `Y` shrinks every round. Monotone in `|Y|`.
- `---0LB_1LC1RB_0LD1RD_1LA0RB` L: deep visits every 4 walk steps over
  `(1)^a 0 (1)^b 0 (1)^c ... Y` with `a ~ 2b ~ 4c`: a binary-like counter of
  1-runs whose low digits sit at the top; regular. Counter.
- `1LA0LB_1LC0RD_1LA---_0RB1RD` L (and its two siblings
  `1LA0LB_1LC0RD_0LA---_0RB1RD`, `1LA0LB_0LC0RD_0RA---_0RB1RD`, walks to 1300
  deep): `(100)^a (1)^5 (001)^b (001|100)^c ... Y`, `a` up 2 every 8 steps,
  `b` up 1 every 16, `c` slower, `Y` consumed at the bottom: a nested
  counter over the input. Counter.
- `---0LB_1RB0RC_0RA0LD_1LC1LD` R and `---1LB_1LB0LC_1LA0RD_1RC1RD` L (the
  first mirrored, they differ in `A 1` and `C 0`; visits to depth 1000):
  `(101)^a (1)^2 0 (1)^3 (011)^b ... Y`, `a` up 1 every 4 steps, `b` up 1
  every 16; a counter of the same kind. Counter.
- `---1LB_1LA0LC_1LA0RD_1RC1RD` L: `(101)^a (1)^7 (011)^b ... Y`, `a` up 2
  every 8 steps, `b` up 1 every 16: the counter of the two above. Counter.
- `---0LB_1RC1LA_1RD0LD_1RB0LD` R: a sibling of the clean bouncer: `D` turns
  `(01)^m` into a 0-run, `B` bounces it back as `(01)^m'` with `m: 10, 16,
  ...` (about 3/2), eating the `1`-run under it, one cell or two a round.
  Monotone in the tail, as for the clean bouncer.
- `---1LB_1RC0LA_1RD1LD_1RB0LD` R: a 0-run eats the 1-run under it one cell
  every two steps, then bounces. Monotone.
- `1LB---_1LC1RD_1LA0RC_0LC0RB` L: `C` turns a 1-run into `0^k`, `B` bounces
  it as `(01)^(k/2)`; halts within a round or two from the words sampled.
  Monotone.
- `1LB---_1LC1RB_1LA1LD_1LC0RD` L: a 1-run is turned into a 0-run three
  cells a step (`D`), then refilled (`B: 1^n`); from `B` on `1^n` over blanks
  the walk escapes. Monotone.

## Log

### 1. The first case by hand [ran, hand]

`---0LB_1RC1LA_1RD0LC_1RB1LC` R (mirrored so visits go left; words nearest
cell first). The walk eats `(10)` blocks under a growing 0-run,
`C: 0^a (10)^(j+1) 1 -> C: 0^(a+3) (10)^j 1`, one walk step each. From
`C: 0^k 1`, by `k mod 6`: 0 -> `0^(k+1) 1` then halt; 1 halt; 2 escape;
3 -> `0^(k+1) 1`; 4 bounce, `C: 0^k 1 -> B: (01)^((k+2)/2)`, then the eating
round ends at `C: 0^(3k/2+2) 1`; 5 escape. Since `k = 6j + 4` gives
`3k/2 + 2 = 9j + 8 = 2 or 5 mod 6`, the round after a bounce always
escapes: **at most one bounce**, from any word of that shape. So the
termination is shallow (the round map is applied once); what the LP lacked
is a class that knows `(a + 3j) mod 6`, a residue of a linear form in two
run lengths, which the one-run classes (`0` mod 2..6) cannot see.
Collatz watch: round map `k -> 3k/2 + 2` on `k = 4 mod 6`, exits on the
other residues, applied at most once. Monotone.

### 2. A survey of the 117 by real walks [ran]

`survey.py` (scratch): 300 words a machine (random, and planted periodic
runs), a random right-entered state, the real walk up to 1500 steps (a step
adds one cell, so a walk past 1500 cells is counted as running on). The
largest number of steps before a halt or an escape (`maxend`), by machine:

| maxend | machines | what it suggests |
|---|---|---|
| 0 to 10 | 58 | every real walk ends within a few steps or runs on: the abstract cycles are spurious, the classes too coarse |
| 11 to 60 | 37 | rounds or long transients, a few of them |
| over 60 | 22 | bouncers and counters (`---0LB_1LC0LC_1RD1LA_1RC0LD` R 236, `1LA0LB_0LC0RD_0RA---_0RB1RD` L 1364) |

So half the group is not bouncers at all: real walks are shallow, and what
fails is the precision of the abstract walk.

### 3. A gap in the candidate classes: exact tails times counted runs [ran]

`---0LB_1RC1LB_1RD0RA_0LB0RC` R: every real walk halts within two steps.
From `B: 1^k X`, `k = 2 mod 3` goes to `B: 1^(k+1) X` and halts, every other
`k` halts at once; the abstract self-loop `B:1111|1` is the count mod 3 the
classes do not keep. With the 1-run counted mod 3 V' fails (a sub-visit
after unbounded growth: the tails are not the blank word alone), and the
bounds lane's tails candidate took only runs counted mod 1. The product of
the two, `run_class((1,), K2=1, mod=3)` times the exact tails (2 words,
`sim` 1), passes extcert's plain check (no weights) at K = 3 at once.

### 4. The candidate search over the gap, and the N lane's refined ranks [ran]

`macsearch.py` (scratch): `lpcert.attempt` (plain walks pass with zero
weights) over the classes the bounds lane did not try, in this order: one
symbol's runs counted mod 2 to 6 (K2 1, 2), each times the exact tails when
those are finite (R the tail classes, `sim` the longest), then without;
multi-cell runs at a fixed phase counted mod 1 to 3; chains of two runs
(`runcert.free_chain` with two stages, counts mod 1, 2, 3, 6); windows of 4
and 5 cells after a run. K = 3 and 4, 70 s a side.

- Pilot on 8 sides: 2 pass, both `run 1 mod 3 x tails`
  (`---0LB_0LC1RD_1RB1LC_0RB1RA` R, `---0LB_0RB1LC_1RD1LA_1LB1RD` L), at
  the 49th try, under a second each.
- The N lane's `utmost rank SPEC --refine PATTERN` (closed set and rank over
  the product of the side automata with a pattern's; certificates need no
  new Lean): on 6 sides of this group, patterns `A:(u)*[0]`, `A:[0](u)*`
  from the walk's blocks (cycle blocks, real-walk blocks, 10, 1, 0, 100,
  110), 10 s each, 14 to 16 patterns a side: 0 of 6. Stopped there to keep
  the Mac for the search above. The clean bouncer of section 1 with
  `A:[0](10)*`, `A:(01)*[0]`, `A:(0)*[0]`, `A:[0](0)*`, `A:(10)*[0](01)*`
  at 20 s: no rank (50 to 103 class transitions left with no strict level).

### 5. The first batch, kernel-checked [ran, kernel]

`docket4x2/maccert.py` is the search of section 4 as a generator (candidates,
`--search`, `--emit` to `lean/Generated/ExtentMac/`, `--proved`); the
certificates are lpcert.py's rows, so `extcert.lean_entry` emits them and
`Extent.decided` needs no new Lean. Lake target `ExtentMacBatch` (root
`lean/ExtentMacBatch.lean`).

- First 46 sides searched (the pilot's 8 and batch 1's 38): **10 pass**,
  `../data/4x2-mac-pass.tsv`. Seven are a 1-run counted mod 2, 3 or 4 times
  the exact tails, one a 0-run mod 2 times the tails, one a 1-run mod 2
  with every class a tail (`---0LB_1RC0LD_0RB1RB_0LA1LD` R), all within the
  first 60 tries and mostly under 2 s.
- `lake build ExtentMacBatch`: 2 parts (0.66 MB), 34 s wall on the Mac with
  Utmost.Extent's olean cloned from the main checkout; **all 10 pass**.
  `#print axioms` on the 10 `_decided` theorems: `[propext, Quot.sound]`.
  Proved list `../data/4x2-mac-proved.tsv`.

### 6. All 117 searched once: 21 pass, kernel-checked [ran, kernel]

`maccert.py --search` (as `macsearch.py`, 70 s a side, 5 processes on the
Mac) over the rest: batch 2 (38 sides) 4 pass, batch 3 (33) 7 pass, two of
them chains (`0LB---_0RC0LD_1RB0LC_1LB1LA` R with `(001)` then `(01)^2k`,
`0LB---_1LC1LD_1LB1RC_1LA0RD` L with `0^2k` then `(011)`). In all **21 of
117**: 13 of group A, 8 of AT. Every certificate is at K = 3 or 4.

- `lake build ExtentMacBatch` with the 21: 5 parts, 83 s wall; `#print
  axioms` on the 21 `_decided` theorems gives `[propext, Quot.sound]` for
  each. `../data/4x2-mac-proved.tsv` lists them.
- The 96 misses all end in "no weights" (the abstract walk has a cycle
  outside the glider for every class tried within 70 s), one in V' too.
  Most stopped before the chain stage (50 to 350 tries in 70 s), so a
  second pass with the block, chain, window and K = 5 stages and 300 s a
  side runs on jobe (`~/scratch/utmost-mac/st2.out`).

### 7. How long the real walks get, and what that rules out [ran]

A certificate of the extent family bounds a walk outside its glider by a
constant times the word's length: along a level `scale * weight + φ` falls
by at least one a step, the weight is at most `max wt` times the length, a
step changes it by at most `d`, and the levels are finite, so a walk from a
word of length n leaves the glider's complement within `C^levels * n`
steps. A side with real walks that end only after exponentially many steps
is out of the family's reach, whatever the classes.

`docket4x2/walkgrowth.py` measures that: for n = 4 to 16, the longest real
walk that halts or escapes from a word of length n (random and planted
periodic words, so a lower bound). On the 96 misses
(`../data/4x2-mac-growth.tsv`):

- **47 bounded** (at most 10 steps for every n; 10 of them at most 2):
  every walk that ends does so at once, the rest are gliders. What fails is
  the classes, not the measure: the abstract walk has cycles the real one
  lacks. `---0LB_1LC1LB_1LA0RD_1RD1RC` L (no walk that ends takes a step):
  its gliders are `D` on anything (`1RD` on a blank) and `C: 101101101 0^k
  Y` with visits nine deep that put one more 0 under the block each step,
  plus families under `(10)^j` whose visits read the bottom; with DFA2 at
  K = 10 the cycle left is `C: (10)^5 | +` and two real self-loops on
  nodes that also halt (`spur.py`, scratch: real witnesses for abstract
  edges). RPNI classes learnt from the words real walks meet (`learnw.py`,
  scratch) fail on four such sides too.
- **37 linear** (11 to 60 steps at n = 16): in reach in principle.
- **12 fast**, superlinear to exponential: `1LA0LB_0LC0RD_0RA---_0RB1RD` L
  (10, 42, 170, 682, 2770 at n = 4 to 12: about `2^n`),
  `1LA0LB_1LC0RD_1LA---_0RB1RD` L (1365 at n = 16),
  `1LA0LB_1LC0RD_0LA---_0RB1RD` L, `---0LB_1RB0RC_0RA0LD_1LC1LD` R,
  `---1LB_1LB0LC_1LA0RD_1RC1RD` L (the counters of the Collatz watch),
  `---0LB_1LC1RB_0LD1RD_1LA0RB` L and `---1LB_1LA0LC_1LA0RD_1RC1RD` L
  (`2^(n/2)`: 15, 31, 63), `---0LB_1RC1LA_1RD0LC_1RB1LC` R (the clean
  bouncer: 222 at 16), `---1LB_1RC0LA_1RD1LD_1RB0LD` R,
  `---0LB_1RC1LA_1RD0LD_1RB0LD` R, `1LB---_1LC1RD_1LA0RC_0LC0RB` L,
  `---0LB_1LC0LC_1RD1LA_1RC0LD` R (90, the `(010)/(011)` bouncer). The
  first nine at least need a counter argument (a measure that is
  lexicographic over the levels of the counter, or an induction on the
  input's length), which no family in `lean/Utmost/` has; for the last
  three the growth may be linear with a large constant.

A dead end this explains: a two-stage lexicographic weight (`lexlp.py`,
scratch: an LP for weights that fall strictly on some walk edges and never
rise, those edges dropped, a second LP on the rest) on
`---0LB_1LC0LC_1RD1LA_1RC0LD` R. With the chain `(0)`, `(010)`, `(011)` as
classes (139) stage 1 makes 104 of 260 edges strict at K = 3 and 152 of 323
at K = 4, and stage 2 finds no strict edge (an SCC of 7 nodes:
`B:010|101`, `C:001|116`, `C:101|116`, `D:000|*`). A fixed number of
linear weights, lexicographic, bounds a walk by a polynomial in its
length, so it could not reach the exponential walks anyway.

### 8. Larger K, and where the bounded sides lose precision [ran]

- DFA2 and DFA2 times exact tails at K = 6, 8, 10, 12 (`bigk.py`, scratch,
  80 s a side) on the 47 bounded sides: **0 pass**, every try "no
  weights" or a timeout at K = 12. A longer prefix does not help them.
- What the spurious edges look like, on `---0LB_0LC1LC_1RD0LA_1RC0RD` R
  (walks that end take at most 4 steps): with DFA2 at K = 4 the SCC is
  `B:0000|+`, `C:0000|+`, `C:1000|+`, `C:1001|+` with 8 abstract edges, of
  which 3 have real witnesses (400 words a node) and those 3 make no cycle.
  `C:1001|+` really goes to `A` or halts or escapes, abstractly also to
  `B:0000`, `C:1000`, `C:1001`; the same shape at K = 6. The visit from
  `C` goes below the prefix, and the class of the rest (one class for every
  nonblank word) cannot tell the sub-visits apart, so their outcomes are
  joined. Of the classes the extent family takes, a reverse DFA reading
  from the far end, the step down from a class to the class below is a
  guess among its predecessors, which is where the run and window classes
  lose it too: a class that a visit can walk down deterministically (a
  top-down classifier, or a product of both directions) is what these
  sides seem to need, and the family has no such thing.

### 9. The N lane's `--refine` on bounded and linear sides [ran]

The first rank-refine try (section 4) was on six sides that section 7
puts among the fast or the linear. A second, with the N lane's current
`refine.py --search` (its blocks, three patterns a machine, 15 s and 250000
conflicts each, the binary built from its `src/`): six linear and six
bounded machines, **0 of 12**.

### 10. The second pass on jobe: nothing more [ran]

`maccert.py --search misses1 8 300 block,chain,win,deep` on jobe (8
processes, nice 12, 69 minutes on a machine loaded to 30): **0 of 96**.
Every side ran out its 300 s (36 to 429 tries), all "no weights", a few
timeouts and one V' failure (`---0LB_1RC0LC_1LA0RD_1LB1RD` L). With the
first pass the run, block, chain, window and K = 5 classes are exhausted
on these sides at what one LP a try can do.

The N lane's run of the e20d855 rank search (fixed on main at 9ab8a9f) over
all 282 holes is the shared one (`jobe:~/scratch/utmost-old/oldrank-certs.txt`,
`4x2-neither.md` section 6). By 18:05 it had ranked
`---0LB_1RC1RB_1LD0RB_1LA0LC` (group A, a miss here); the counters of
section 7 are the machines here it is likeliest to reach, since a rank
over side automata is not bound by the length of the word as an extent
walk is. `1LB---_0RC0LB_0RD1RD_1LA1RC` is in both this pass list and the N
lane's `4x2-refine-proved.tsv`; either theorem does.

---

# Macro-rule tooling lane (2026-12-29)

Sections 1–10 above are the walk-macro lane of 2026-12-28 (groups A and AT by
extent walks). From here on the file is the tooling lane for layer 1 of the
hand `hE` proofs: macro steps as rewrite rules on symbolic configurations,
checked in Lean by reflection, inferred in Rust. The termination lane (layer
2, `4x2-termination.md` in its worktree) builds against the format below.

## Rule format

Version 1, 2026-12-29. Changes get a dated note at the end of this section.

### What a rule says

A *symbolic configuration* is a machine state, the head's cell, and the two
half-tapes as lists of *segments* ending in a *tail*:

- a segment is one cell `a`, or a run `(u)^e`: the word `u` repeated `e`
  times, `e` an affine expression `c + a₁x₁ + … + aₖxₖ` in natural-number
  variables (`x`, `x+1`, `4k+2`, `2x+y+3`);
- a tail is `…` (an arbitrary half-tape, left abstract) or `$` (blanks for
  ever).

A *rule* `LHS ⟹ RHS` says: for every value of the variables and every pair of
tails, the machine started in `LHS` reaches `RHS` (in zero or more steps; a
rule proved by execution always takes at least one). `LHS ⟹ halt` says it
halts. The two sides of a rule have the same tail kinds, and a `…` tail is the
same half-tape on both sides: the run between them never reads it. So a
rule is a statement about a finite stretch of tape whose length depends on
the variables, and it holds whatever lies beyond it.

Side conditions are substitutions, not hypotheses: a rule for `x ≥ 1` is
written with `x+1` where `x` was, and a rule for even `x` with `2x`. Every
variable ranges over all of ℕ. A case split is a set of such rules whose
substitutions cover ℕ (`x ↦ 0 | x+1`, `x ↦ 2y | 2y+1`, ...).

### Text form

    LEFT  q  RIGHT

with the head on the first cell of `RIGHT`, both sides in tape order (left
to right, as printed), `LEFT` starting with its tail and `RIGHT` ending with
its tail. Cells are digits, a run is `(word)^e` (`1^x` for a one-cell word).
State letters `A`–`Z`, written between the sides with spaces around them.
Examples, from #34 and T26:

    … 0 0  B  (0 1)^x …        ⟹   … (1 0)^x 0 0  B …     (T26's right pass, x tokens 0 1)
    … 0 0  B  1^x …            ⟹   … 0^x 0 0  B …
    … 0 1 1  C  1 …            ⟹   halt                    (T26's left pass on 0 1 1)

`utmost macro` reads and prints this form; `#` starts a comment.

### Lean (`lean/Utmost/Macro.lean`, namespace `Utmost.Macro`)

- `Exp` is `⟨c, a⟩`, the value `c + Σ a[i] * ν i`; coefficient lists are
  compared with missing entries as 0, so an `Exp` has one normal form.
- `Seg n` is `.cell a` or `.run u e`. `Side n` is `⟨segs, free⟩`, `free` for
  `…` and not for `$`. `SCfg m n` is `⟨q, L, R⟩`, and its denotation at
  variables `ν` and tails `tl`, `tr` is
  `.running q (Tape.atR (L.denote ν tl) (R.denote ν tr))`: the head on the
  first cell of `R`. **`L` is stored nearest cell first**, like
  `Tape.left`, and so is the word of a run on the left (the text form's
  `(0 1)^x` on the left is `.run [1, 0] x` in Lean).
- `Rule m n` is `⟨lhs, rhs : Option (SCfg m n)⟩` (`none` for halt), and
  `Rule.Holds M r` is the statement above:
  `∀ ν tl tr, Reaches M (r.lhs.denote ν tl tr) (c.denote ν tl tr)` for
  `r.rhs = some c`, `Halts M (r.lhs.denote ν tl tr)` for `none`.
- `checkRules M rules = true` (one `decide +kernel` per machine) gives
  `Rule.Holds M r` for every rule in the list (`checkRules_sound`).

What the termination side gets is the list of `Rule`s as data plus a proof
of `Holds` for each. A measure over `SCfg` instances (an affine form in the
variables, or a weighted automaton over the segments with the tails' classes
quantified, as `Rank.check` does for single steps) can be checked against
`r.lhs`/`r.rhs` by its own `decide`.

### How a rule is proved (certificate, produced by Rust)

A certificate is a list of steps run by a symbolic executor in Lean, with the
final configuration compared to `RHS` syntactically (`Exp`s by normal form):

- `micro k`: `k` machine steps. The head's cell must be explicit: a cell, the
  first cell of a run whose exponent has constant part ≥ 1 (the run is
  unrolled once), or a blank at a `$` end. A `…` tail is never read.
- `unroll`/`roll` at a segment: `(u)^(e+1)` ↔ `u (u)^e` or `(u)^e u`.
- `apply j σ`: rule `j` (earlier in the list) at the instance `σ`
  (variables of `j` ↦ `Exp`s in the current rule's variables), matched as a
  prefix of each side; what lies beyond the match becomes `j`'s tail.
- `iter j`: rule `j` is a crossing `c q u … ⟹ … c x q` (the context `c`
  behind the head restored after one copy of `u`); the head facing a run
  `(u)^e` crosses all of it, leaving `(x)^e`. One induction lemma, proved
  once, for each direction.
- induction on a variable `k`: a base certificate for `k = 0` and a step
  certificate for `k+1` in which `self σ` applies the rule itself at an
  instance with `σ(k) = k`.

This is the shape of Ligocki's proof system and of Marxen–Buntrock's
macro machines with repetition (shift) rules, with the proofs replayed by a
checked executor instead of trusted.

### Next layer: nodes, splits and edges (planned, for coverage and `hE`)

Rules alone don't give `hE`; the exempt set has to be covered and every
continuation followed. The plan is a finite graph: *nodes* are `SCfg`
patterns; a node's instances are split into cases (exponent substitutions
covering ℕ; a `…` tail split into `$`, `0 …` and `1 …`); each case ends in a
rule whose `RHS` is halt, a configuration in the closed set (for every tail
class), or an instance of another node, given by an exponent map (affine)
and a tail map (a fixed word put in front of the tail, or the first cell of
a split tail taken off). Termination is then a measure that falls along
every cycle of edges, which is the other lane's object; coverage is a check
that the exempt classes of the `Mitm` lie inside the nodes' instances.

What v1 can't say: a pass over an *arbitrary* word (T26's `rp` over any
mix of `1` and `0 1`, #34's right pass over any number of even runs). For
that the plan is v2: a segment `tok T X` over a token table `T` and a
word variable `X` (a list of token indices), with a pass over it as one
rule whose output is `tok T' X` reversed (a token homomorphism, one crossing
rule per token with a shared context), and later a multi-mode transducer.

### Changes

- 2026-12-29: v1 written.
- 2026-12-29, as built: the Lean step names are `micro k`, `reshape right op k i` (op 0
  `(u)^(e+1) → u (u)^e`, 1 `→ (u)^e u`, 2 `u (u)^e → (u)^(e+1)`, 3 `(u)^e u → (u)^(e+1)`, at
  segment `i` of the right or left side), `apply j σ`, `iterR j` / `iterL j` (the crossing step
  `iter j` above, one per direction), and `self σ` inside `Cert.induct k base step`. The final
  comparison ignores runs that are empty at every value (`dropEmpty`), so the base case of an
  induction can leave `(u)^0` behind. The planned node layer is built for cell-only nodes
  (`lean/Utmost/MacroGraph.lean`, log §3); its exits carry a node index, and the extras and
  quantity maps are computed in Lean from the rules rather than written down.

## Log (tooling lane)

Marks: [ran], [hand], [read], [lean], [open], [dead].

### 1. The checker [lean]

`lean/Utmost/Macro.lean` (about 1,300 lines, no `sorry`, `checkRules_sound` on
`[propext, Quot.sound]`): the v1 format above, a symbolic executor with
certificate steps `micro`, `reshape`, `apply`, `iterR`/`iterL`, `self`, and
induction on one variable. `lean/Utmost/MacroTest/T26.lean` checks six rules of
T26 by one `decide +kernel` (0.25 s wall for the file): the two token crossings
of the right pass (`… 0 0 B 1 …`, `… 0 0 B 0 1 …`), the crossing of `1^x` by
`iterR` and again by induction on `x`, the crossing of `(0 1)^x`, and `A` on 1
halting.

A pitfall met on the way: a function that recurses on the second argument in
one clause and the first in another (`eqL` as first written) is compiled by
well-founded recursion, and `decide +kernel` then reports "did not reduce"
with no hint of where. Every function the executor calls is structural now.

### 2. Rust: `utmost macro` and `utmost macro-graph` [rust]

`src/macrorule.rs` mirrors `Macro.lean`'s executor step for step (`check_rules` here passes iff
`checkRules` passes in the kernel), and adds a prover: `drive` runs a symbolic configuration
forward, recording the certificate and building and proving a crossing rule whenever the head
meets a run (`iterR`/`iterL`). `prove` splits exponents (`x ↦ 0 | x+1`) and tails
(`$ | 0 … | 1 …`) where the run depends on them. `utmost macro SPEC --from CFG --stop ANCHOR
--lean NAME` prints the rules and a Lean module. Its T26 output
(`lean/Utmost/MacroTest/T26gen.lean`, the right pass over `(0 1)^x 1^y` and the left pass over
`1^x`) checks by `decide +kernel`, axioms `[propext, Quot.sound]`.

**The finding: node graphs over free tails close where segment rules can't.**
`src/macrograph.rs`. A node is a state and fixed cells around the head, each side a free tail
or the blank end. Each case of a node (split on its tails' next cells) runs until one of:
- it halts;
- every instance is in the closed set (checked over all classes the free tails can take);
- it is an instance of a node, the cells past that node's pattern going onto its tails.

A pass over any token word is then a self-loop at one node, with no word variables or v2
segments needed. Start nodes come from the exempt marks themselves: for each marked class
tuple, the cells every half-tape of that class must start with (forced prefixes of the side
automata).

| hole | start node | window | nodes | edges | halt | closed set | to nodes | open |
|---|---|---|---|---|---|---|---|---|
| T26 (closed) | `… C 0 1 …` | 3 | 4 | 82 | 1 | 13 | 68 | 0 |
| #34 (open) | `… B 0 1 1 …` | 3 | 3 | 77 | 3 | 20 | 54 | 0 |
| #34 | | 5 | 5 | 91 | 3 | 24 | 64 | 0 |

`--validate 3000`: for 3,000 random instances of every node, exactly one case matches, and the
concrete run does what its exit says (closed set by direct automaton evaluation). 0 failures
on both.

What is left for `hE` is that every path through node edges is finite. The quantities are the
symbol counts of each free tail; an edge maps them affinely (`+const`, the case's cells off the
source and the extras onto the target). `decidability/data/macro/{t26,n34,n34-w5}.ltg` hold
these graphs in the termination lane's LTG text form, sent to that lane 2026-12-29. #34's hand
measure has a bigram term (`16·#00`); if unigram counts don't rank it, bigram quantities or a
wider window are the next things to try.

### 3. Survey: layer 1 closes on every `hE` hole [ran]

`decidability/data/macro/survey.tsv`. Cell-only graphs (window 3, depth 6) on all 66 rows of
`4x2-narrow-exempt.tsv` with a narrowest exemption:
- 21 rows have their start nodes from the marks of the hole's Lean file, with closed-set exits;
- 45 have them from the pattern text with no closed set, so only halt and node exits.

Every one closes with 0 open cases and 0 validation failures (200 random instances per node),
48 of them holes still open. Sizes: 2 to 25 nodes (median 11), 22 to 208 edges (median 125),
at most 25 s each. Inferring the macro steps is therefore not the bottleneck on any `hE` hole;
the whole difficulty sits in termination over the abstraction.

### 4. The bridge to `Ltg.reaches_of_abs` [lean]

`lean/Utmost/MacroGraph.lean` (no `sorry`; `Graph.hE`, `Graph.abs_step` on
`[propext, Quot.sound]`). `Graph.check M A E` checks the following:
- the rules (`checkRules`);
- that `SL`/`SR` are closed state sets of the side automata;
- coverage: every class tuple marked by `E` has a start node of its state and head symbol whose
  cells are forced by the classes (`forced`: every half-tape of the class starts with them);
- that each node's split tree reaches edges whose rules start at the leaf's pattern;
- each exit: a halt, every instance in the closed set (`markedOK`, over every class the free
  tails can have), or an instance of a node (`prefixOf`).

`Graph.ltg` computes the transition graph over tail counts in Lean, so `utmost ltg` and
`Ltg.wf_of_check` apply to it unchanged. `Graph.abs_step` is exactly the `h` of
`reaches_of_abs` for `Graph.Abs c (i, x) := c = node_i.denote [] tl tr ∧ x = counts tl ++ counts tr`.
`Graph.hE` is then `hE` from `graph.check … = true` and `WellFounded (Ltg.Step graph.ltg)`.

`utmost macro-graph … --lean FILE` emits the module:

| graph | nodes | edges | rules | `decide +kernel` | memory |
|---|---|---|---|---|---|
| T26 | 4 | 82 | 82 | 3.6 s | 1.37 GB |
| #34 | 3 | 77 | 77 | 1.0 s | 0.63 GB |

These are `lean/Utmost/MacroTest/{T26graph,N34graph}.lean`, in `lake build MacroTests`, not a
default target.

### 5. Why these graphs don't terminate, and what didn't fix it [dead]

The termination lane's `lasso.py` finds pumpable cycles in all three LTGs: T26 at
`N0(0,0,1,1)` via `e3 e59`, r1 +3 a round; #34 at `N0(0,0,1,k)` via `e17 e65`, at window 3 and
window 5 alike. So `WellFounded (Ltg.Step graph.ltg)` is false for them, not just unproved.

The cause is in the abstraction, not the edges. Cells an exit pushes onto a tail become bare
counts, and the next split of that tail (`0 … | 1 …`) can read them as anything. The concrete
lists are exact, but the counts forget the order at the junction. Tails behave as stacks (a
left pass reads what the right pass wrote, last in first out), so no fixed window keeps enough
order.

Tried: labelling each free tail with the set of its classes under the closed set's own side
automata. A split takes preimage sets and `$` needs class 0, so pushed cells can't be misread.
T26 then reached 2,000 nodes (105 start nodes, 642 cases open at the node limit) without
settling. Those automata separate halting behaviour near the head, not the token structure of
the passes, so the sets fragment. Code removed.

### 6. What would make the graph rank: run-length nodes [open]

The termination lane's hand LTG for T26 (`decidability/docket4x2/term/t26.ltg`, 8 nodes,
ranked in 2 lexicographic stages) holds the first gap as an exponent in node identity and the
rest of the gap list as counts. The automatic version keeps blocks as exponents:
- nodes whose sides are `a^(x+1)` blocks near the head (the exponents are quantities);
- exponent splits `x ↦ 0 | x+1` (`prove` already makes them, `Tree::Var`);
- exits whose target exponents are affine in the case's (a `τ` per edge);
- the RLE comparison of an end configuration with a node pattern (merging cells and
  single-symbol runs).

`Macro.lean` already handles runs. In `MacroGraph.lean` the pieces are:
- `qty` gains the node's exponent values;
- `Split.var k z s`;
- `exitOK` gets `τ`, and `prefixOf` compares up to run-length normal form;
- the variable layout of an `Ltg.Edge` becomes exponents first, then the counts.

`lasso.py` is the quick screen for each try.

### 7. Prior art [read]

A `gaslamp gemini` consult (job `gm-20261229-101826-64ba`) opened the primary files. These are
its reports, not checked here:
- **Ligocki** (`sligocki/busy-beaver`, `Code/Macro/Proof_System.py`). It strips a
  configuration to its block symbols with exponents ≠ 1 dropped. When the same stripped
  configuration recurs three times in arithmetic progression, it generalizes the exponents to
  linear expressions and simulates one loop symbolically. It emits `Diff_Rule` (`x → x + c`) or
  `Iterated_Rule` (per-variable `x+c`, `x−c`, `m·x+b`). Proved rules are used inside later
  proofs at prover levels ≥ 2. Rules are trusted, not replayed. Our `drive`/`prove` is the
  same shape, with the certificate replayed by `Macro.checkRules`.
- **Coq-BB5**:
  - `Decider_RepWL.v`: configurations are two stacks of `RepeatWord` blocks, `w^k` for
    `k < T` and `w^{T+}` past a threshold. It looks for a closed graph of them by macro-stepping
    one block and branching `w^{T+}` into `w^1 w^{T−1}` and `w^1 w^{T+}`.
  - `Decider_NGramCPS.v`: n-gram contexts, closure gives non-halting.

  Both prove non-halting by closure only, with no measure. RepWL's run-length nodes are the
  abstraction §6 asks for, with exponent quantities added for the measure.
- **busycoq** (`verify/Individual.v`): the `^^` (`lpow`) lemmas (`l |> [1;0]^^n *> r -->* …`)
  are proved by `induction n` with `execute`/`follow`. That is our `Cert.induct` with `self`;
  `verify/Bouncers.v` has a computable symbolic tape with checked shift rules, closest to
  `Macro.lean`.
- **Marxen–Buntrock 1990** (mrob.com copy): block macro machines and run-length exponents.
  A run is crossed in one step by a state- and direction-preserving transition, our `iterR`
  with a one-cell context. The general rule-proving ("CTRs") is from Marxen's later pages, not
  the 1990 paper.

---

# Run-length nodes (rl lane, 2026-12-29)

The fix §6 names: node quantities that are block exponents, so the cells an exit pushes stay
exact as long as they form runs. Scratch in the session scratchpad, `rl/`.

### 8. The pump on T26 is a reversed junction [ran]

`lasso.py` on `data/macro/t26.ltg` pumps `N0(0,0,1,1)` by `e3 e59`. The two rules:
- e3: `$ C 0 1 0 1 …  ⟹  $ 1 0 C 0 1 1 …`
- e59: `$ 0 1 C 0 1 …  ⟹  $ C 0 1 1 0 1 1 …`

e3 leaves `1 0` (tape order) on a closed left side. N0 is `… C 0 1 …`, so those two cells go into
the left tail as counts `(1, 1)`, and e59 reads them back as `0 1`, the other order. A node
that held what e3 wrote would make the read exact; the question for run-length nodes is
whether "what was written" stays bounded once runs are blocks.

### 9. Run-length nodes in the builder; nothing ranks with them [ran]

Built in `src/macrorule.rs` and `src/macrograph.rs` (Rust only so far):
- reshape ops 4–7 (`Step::Reshape`): take `k` cells as `(u)^1`, merge `(u)^e (u)^f`, rotate
  `x (w x)^e` to `(x w)^e x`, drop a run that is empty at every value;
- `Case::sigma`, the start's variables in the case's, so exponent splits (`Tree::Var`) carry
  through to edges;
- node patterns with runs `(u)^(x+c)`; an exit fits a target node with a `τ` (the target's
  exponents affine in the case's) and extras (cells or runs past the pattern, onto its tails);
- new nodes from `generalize`: normalize (absorb copies next to a run, merge runs of one word),
  fold repeated words of up to `--fold K` cells, keep a window of segments, each exponent a
  fresh variable; a node of the same shape is widened and the build restarts;
- `--keep-closed K` and `--max-extra K` make a new node rather than spill cells onto a tail;
  `--sample K` seeds nodes from concrete runs, folded;
- the LTG quantities are the exponents then the tail counts, and `validate` inverts `σ` to
  check every edge on random instances (instances in open cases skipped).

With the defaults it reproduces the cell-only graphs (T26: 4 nodes, 82 edges, the same pump).

**T26.** 0 validation failures in every run below; none ranks.

| options | nodes | edges | open | `utmost ltg` | lasso |
|---|---|---|---|---|---|
| defaults | 4 | 82 | 0 | no | `N0(0,0,1,1)`, r1 +3 a round |
| `--fold 4 --keep-closed 2` | 17 | 111 | 0 | no | left tail +2 ones a round |
| `… --max-extra 1` | 69 | 173 | 0 | 106 of 162 left | left tail +1 one a round |
| `… --window 6 --sample 30` | 600 (cap) | 795 | 17 | 46 left | right tail +4 a round |

**Survey** (`decidability/data/macro/rl-survey.tsv`; rows 1–25 of `4x2-narrow-exempt.tsv` in a
13-minute budget; 15 s a build, 20 s an LP): 0 of 25 rank cell-only, 0 with `--fold 4
--keep-closed 2`, 0 with window 5 as well. Runs grow the graphs 2–40×, and on 15 of the
pattern-start rows the run-length build times out at 15 s. The best LPs still leave 18–35% of
the edges unranked.

**Why runs don't fix it.** What a pass writes is a word over the pass's tokens, not a run. T26's
left pass writes `{1, 1101}*` in the order of the gaps it reads, so the first exit past the
window still pushes it onto a tail as counts, and the right pass reads those counts in any
order: a spurious `0 0` turns it early. Every pump in the table above is such a junction (e.g. an
edge pushing `1^y` into the right tail counts as `b1 + y + 1`). The junk phase has a second
need: the right side is "what this pass wrote, then `1101`, then the old right side `Y`", and
the measure there is `|Y|`, so the written part and `Y` can't share one tail's counts.

**What would: star segments.** A segment `{w1, …, wk}*` standing for any concatenation of the
tokens, with one count per token as quantities. A run is the star of one word. Made from a
node's self-loop outputs (the words its loop edges push onto one side), it keeps a pass's output
exact up to token order, gives the junk phase its boundary, and is read by a split on the first
token (`empty | w_i ⧺ star`). The hand LTG's `Fd(x, p, a, n, c, m, d)` is exactly this: the
written part's counts `(m, d)` held apart from the unread tail's `(n, c)` until the right pass
ends (`da2` merges them). In Lean it needs a word per star in the denotation (`Abs` existential
over it, counts as `qty`), `Split.star`, fits that absorb token copies before a star, and a
`markedOK` closure over tokens; no rule step reads into a star, so `checkRules` treats it as an
opaque block.

### 10. A Rust prototype of star segments: exact, but the graph doesn't settle [ran, open]

`utmost macro-graph … --stars K` (Rust only; `emit_lean` refuses star graphs).
- `Seg::Star(tokens, counts)` in `src/macrorule.rs`. No step reads into a star. The prover
  splits it (`Why::Star`, `Tree::Star`) into empty (every count variable 0) or "token `t`
  first" (`x_t ↦ x_t + 1`, then `w_t` as cells before the star).
- Four star reshapes (`Step::Star`): insert an empty star, absorb a token's cells or a run of
  it, and widen the token set.
- Rules are checked symbolically as before: the star is carried along as an opaque block.
- `star_node` makes a star where a node's own case ends with a word the node lacks: after the
  window on a free side, or between the matched prefix and suffix on a closed one. A word
  before an existing star that doesn't parse into its tokens becomes a new token.
- Fits absorb token cells and runs before a star, and leave the cells the pattern wants after
  it. Exits never spill a star into a tail.
- `validate` matches stars concretely. Any word with the counts is accepted, and every case
  matching an instance is checked, since tokens like `1`/`11` spell one tape two ways.

On T26 the start node becomes `… {001|00101|0010101}^(x2,x3,x4) C 0 1 {1011|11}^(x0,x1) …`.
What the left pass writes on the right, and what the right pass leaves on the left, are stars.
The right pass is a self-loop crossing one token per edge: `N1(y0+1, …) -> N1(y0, …, y2+1,
y3+1, …)` takes the first cell of `1011` and leaves `011` as a token.

| `--stars 8` with | nodes | edges | open | restarts | validate | `utmost ltg` |
|---|---|---|---|---|---|---|
| depth 2, spilling stars allowed | 12 | 48 | 0 | 10 | 0 / 3,600 | 34 left |
| depth 2, ≤ 40 nodes | 40 (cap) | 115 | 3 | 9 | 0 / 12,000 | 46 left |
| depth 2, ≤ 150 nodes | 150 (cap) | 319 | 0 | 13 | 0 / 7,500 | 147 left |
| depth 2, ≤ 400, 400 restarts | 400 (cap) | 813 | 0 | 235 | 0 / 8,000 | LP over 60 s |
| `--fold 4`, ≤ 400 | 400 (cap) | 745 | 87 | 250 | 0 | — |

Depth 3 grows a left star to 43 tokens unless words that parse into the existing tokens are
refused (`parses`); even then it runs into the restart limit.

Why it doesn't settle: the cells between the head and a star grow without bound, e.g. `… {…}
1 0 1 0 1 0 1 0 0 0 0 0 0 0 B {1011|11} …`. `generalize` stretches the window to keep the
star, so every length becomes a node. Once a node cap is hit, the "take any fit" fallback
spills stars and the pumps come back. The 12-node graph, built before exits were barred from
spilling stars, pumped exactly there: `e11` put `N1`'s right star into `N6`'s tail counts. At 150 nodes, the left tail gains two 1s a round, both through capped fits.

What's left for this route, in order:
1. Keep the region between the head and a star bounded: fold it into the star (as tokens) or
   into runs.
2. A node identity that ignores star token sets for widening but not for fits.
3. Once T26 settles and ranks, the Lean side (§9's list).

The hand LTG's 8 nodes suggest the right abstraction is coarse: nodes at pass ends, the first
gap as an exponent. The visit-by-visit builder is far finer than that.
