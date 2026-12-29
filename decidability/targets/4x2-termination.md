# (4, 2): termination certificates for macro rewrites (term lane, 2026-12-29)

Layer 2 of the tooling pair. The macro lane (`4x2-macro.md`, "Rule format", on its own
branch) turns the run between frontier visits into rules on words; this lane proves that
the rules can't be applied for ever, which is what `hE` of `machineDecidedBy_of_rank_exempt`
(`lean/Utmost/Exempt.lean`) is missing on the frontier-exempt holes.

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing yet.

## 0. Framing [read, hand]

- A rank's level (`lean/Utmost/Rank.lean`) is already a matrix interpretation of the
  one-step machine as a string rewriting system (`left q right`), refined by side automata.
  So matrix interpretations of the *single-step* system add nothing over `utmost rank`; the
  rank search has looked there, and on the hE holes it fails without the exemption.
- What the hand measures have that a rank lacks: they are measured only at frontier
  visits, on a word from which the clean part has been cut away (T26's `strip3`, T25's
  `strip01`, #34's prefix `[2, 6^k]`). Between two visits the head crosses the clean part,
  so any per-step potential has to carry the bounce through it.
- So the target is termination of a rewrite system *at the visit level* (or at the level
  of macro steps that skip the clean part), with symbolic run lengths. T26's visit map
  `Phi`, with `F` and `strip3`, turns out to be a plain string rewriting system over
  `{0, 1}` plus three markers, with no parameters at all: `F` is letter-to-letter
  (`F 1 -> 0 F`, `F 0 0 -> 0 1`, `F E -> 0 1 E`, ...; section 1).

## 1. T26's visit map as a plain SRS [ran]

`decidability/docket4x2/term/t26.srs`: 16 rules over `{0, 1, V, S, F, E}` (`V` about to
bounce on `r`, `S` = `strip3` of what `F` wrote, `F` the left pass with its accumulator `p`
as the `0`s to its left, `E` the blank end). `t26check.py` runs it with `F` first, then `S`,
then `V` (the machine's order) and matches `Phi` (`blocks/t26phi.py`) on all 823,543 gap
lists with gaps <= 6 and length <= 7. `loops.py`: no cycle and longest derivation 18 under
*every* strategy from every word of up to 7 symbols, so the system looks terminating.

`utmost srs` (`src/srs.rs`): matrix interpretations over N (Hofbauer–Waldmann: corners >= 1,
top-right entry strict), rule removal in stages, SAT over binary entries with bounded product
width, exact re-check in u128. Unit tests pass (`a a b -> b a a` needs d = 2). On t26.srs:
d <= 5 with entries <= 3 finds stages removing 7 of 16 rules, then nothing; d = 3, 2-bit
entries is `Unknown` after 10^6 conflicts (153 s). By hand, the obstruction is clear: `F`
must carry 8 units of potential to pay for writing past the blank end (`F 0 1 E` adds 4
cells), but `V 0 0 1 -> S 0 F` can only hand it 4 unless the potential knows that an `F`
reaching the end has already written a first gap >= 4 (the hand proof's "an output that
reached the end starts with a gap of at least 4"). That needs the interpretation of `S 0^j
F` to depend on `j`, i.e. dimension well above 4 with this alphabet. [open]

## 2. Linear transition graphs: `utmost ltg`, `Utmost.Ltg` [ran, lean]

The macro lane's planned graph layer (`4x2-macro.md` on its branch, "Next layer: nodes,
splits and edges") has nodes = symbolic configurations, edges = case split + rule + exponent
map + tail map, and leaves "a measure that falls along every cycle of edges" to this lane.
That object, with tails abstracted by symbol counts, is a *linear transition graph* (LTG):
nodes with natural quantities, edges `n(σ) -> m(τ)` with affine arguments in the edge's own
variables, side conditions as substitutions.

- `src/ltg.rs` + `src/lp.rs`: lexicographic linear ranking functions (per node: natural
  weights and a constant), one LP per stage maximising the number of strictly falling edges
  (the strict set of a cone is closed under sums, so one optimum gets all of them), dense
  one-phase simplex (the origin is feasible), integers by rationalising and clearing
  denominators, exact re-check. Edges no linear function lowers are reported (the core).
- `lean/Utmost/Ltg.lean`: `Edge`, `Step`, `Rk`, `check`, `wf_of_check` (no infinite path,
  via `Rank.lexFalls_wf`), and `reaches_of_abs`, the bridge: if every configuration with an
  abstract state reaches `stop` or reaches one whose abstract state is a graph successor,
  every such configuration reaches `stop`. That is the shape `hE` needs. Axioms: `wf_of_check`
  `[propext, Quot.sound]` on an emitted example, `reaches_of_abs` none.
- `utmost ltg FILE --lean NS` emits the graph, ranks and stage table with
  `check ... = true := by decide +kernel`; a 3-edge example checks in 0.2 s.
- Message sent to the macro lane offering this as their graph's target format.

## 3. T26's measure, rediscovered on a hand LTG [ran, lean]

`decidability/docket4x2/term/t26.ltg` is the map `Phi` written from `Fc` in
`lean/Decidability/M4N2/Blocks/T26.lean`. It has 8 nodes and 36 edges. Its quantities are gaps
`n` and cells `c` of the part of the gap list the map has not read. The node carries what has
been read: the first gap (`V1`, `V2`, `V4 x`), strip3 in progress (`S`), the pass with its
accumulator (`Fs p a`), and the pass once the first gap it wrote is `x + 4`
(`Fd x p a … m d`, with `m`, `d` the gaps and cells written). `Fd` is the fact the SRS search
lacked in §1. `utmost ltg` ranks it in 1 ms, in 2 stages, with all weights at most 25:

    V1 n + 3c + 2    V2 n + 3c + 10    V4 3x + n + 3c + 7    S n + 3c + 1
    Fs 3p + 3a + n + 3c + 10    Fd 3x + 3p + 3a + n + 3c + m + 3d + 25;  then Fd: c

Restated on the whole list at a visit, it is `gaps + 3·cells + bonus(first gap)`. The bonus is
-5 for gap 1, 0 for gap 2 and -9 for gaps of 4 or more. The hand measure has the same shape,
`2·cells + bonus` with bonuses 5, 8, 2, or -3, 0, -6 relative to gap 2: gap 2 is dearest and
gaps of 4 or more cheapest. The second stage is the inner pass's unread input.

The certificate is kernel-checked in `lean/Term/T26Visit.lean`, emitted by
`utmost ltg … --lean Term.T26Visit`. The file is 7 KB. `lake build Term` builds the module in
0.31 s, and `graph_wf` uses the axioms `[propext, Quot.sound]`. `lean/lakefile.toml` gains the
`Term` lib, which is not a default target. What it lacks for `hE` is the abstraction lemma: each
case of `Fc`, `strip3` and the bounce is an instance of an edge. `T26.lean`'s equations for `Fc`
give those almost directly. With the lemma, `reaches_of_abs` would take the place of the hand
measure section (lines ~397–617). [open]

## 4. The macro lane's node graphs have pumpable cycles [ran]

`decidability/data/macro/{t26,n34,n34-w5}.ltg` are on the macro branch at 99c560e. Their nodes
are cells around the head with free tails, and their quantities are the symbol counts of each
tail. `utmost ltg` makes no edge strict on any of the three (68, 54 and 64 edges left).

`term/lasso.py` explains why. It does a depth-first search over concrete abstract states for a
path `s -> s' >= s` at one node that applies again from `s'`. On T26, `N0(0,0,1,1)` takes
`e3 e59` to `N0(0,0,1,4)` and pumps six more rounds; `e7 e60` and `e11 e61` pump the same way.
On #34, at windows 3 and 5 alike, `N0(0,0,1,k)` takes `e17 e65` to `N0(0,0,1,k+2)`. So the
abstraction has infinite paths and no measure of any shape exists on it. The cells an exit
pushes onto a tail become counts, and the next split's `0 … | 1 …` case can then read them as
anything. Neither a wider window nor bigrams fix this unless the junction is kept. Two fixes
were proposed to the macro lane by message: keep pushed cells as fixed context until a split
reads past them, or use token-word tails (their v2). `lasso.py` takes seconds and screens any
`.ltg` before an LP: having no pumpable cycle is a precondition for any certificate.

## 5. A sampled map of the 65: which visit sequences a linear measure ranks [ran]

`term/vmeasure.py` takes, per machine, 600 runs from exempt configurations of the narrowest
exemption (`data/4x2-narrow-exempt.tsv`, free side 8/16/32 cells), with evtc's closed set. Every
pair of consecutive exempt visits in a run that ends is a constraint. The features are on the
tape read from the visited frontier, after stripping `pre (u)*`: the 12 strips that cut most,
with a prefix of at most 7 cells and a period of at most 7. They are length, ones, bigram and
trigram counts (all at weight >= 0), and one-hots of the first 1–4 cells and of the state, which
are free. One LP (HiGHS) asks for a single linear level; if that fails, lexicographic stages are
tried. `term/vsurvey.py` runs all 65 in about 95 s, and the results are in `term/vsurvey.tsv`.

These are samples and not proofs. A fit is a candidate measure that a weighted automaton
computes on the visit word.

- **The hand measures come back.** T26 at `B:.*00[0]` strips `0(0001)*` (strip3) and fits
  `1.5·len - 2.67·[gap 1] - 1.5·[gap 3] - 5.33·[gap >= 4]`, against gap 2. That is the hand
  bonus's shape (-3, 0, -6 per 2·cells). T25 at `B:.*[0]` strips `0(01)*` (strip01). #34 at
  `B:[0]110.*` strips `0(1101111)*`, a period of 7 cells, which is `[2, 6^k]`, and 0 of 255
  pairs are left. At #34's narrowest exemption, 73 of 230 are left. The visit set matters as
  much as the features.
- **One linear level fits every sampled pair** for 26 holes:
  - few, 15 of 21: #2 3 5 6 7 8 9 10 11 12 13 15 19 20 21;
  - growing, 6 of 21: #22 24 26 28 32 39;
  - long, 5 of 23: #45 46 47 59 64.
- **Close**, with at most 7 distinct pairs left: #4 (7), #14 (1), #25 (5), #51 (2), #52 (1),
  #54 (2).
- **Far**, the other 33: #16, 30, 35, 36, 41, 57, 61 keep more than 100 pairs, and #44 finds
  no stage. The longest chains are in the long tier (#60 105 visits, #61 96, #58 89), where a
  flat measure in local features is not expected. Those want a richer visit abstraction or
  nested levels.

## 6. Costs

| object | search | certificate | kernel |
|---|---|---|---|
| T26 visit LTG (`utmost ltg`) | 1 ms | 8 nodes, 36 edges, 2 stages, weights <= 25; 7 KB Lean | 0.31 s |
| toy 3-edge LTG | <1 ms | 3 edges | 0.2 s |
| T26 SRS (`utmost srs`) | partial in 21 s; `Unknown` at 153 s | none | – |
| macro graphs, LP | <10 ms each | none: pumpable cycles | – |
| vmeasure, one hole | 0.4–4 s | samples | – |
| vmeasure, all 65 | ~95 s | samples | – |

# The certificate pipeline (term2 lane, 2026-12-29)

Sections from here are the second termination lane: the first kernel-checked `hE` through a
certificate, then open holes. Marks as above.

## 7. T26's frontier measure replaced by the certificate [lean]

`lean/Decidability/M4N2/Blocks/T26.lean` now proves the frontier by `Term.T26Visit.graph_wf`.
The hand measure (`cells`, `bonus`, `mu`, `cells_fc`, `mu_fc`, `mu_step`, `front_one`) is gone;
the old file is in git at 0cb343f. `BlocksBatch` builds (21 jobs, T26 35 s, almost all of it the
rank check), `decided` on `[propext, Quot.sound]`.

- **The bridge used is `Ltg.ind`** (new in `lean/Utmost/Ltg.lean`), not `reaches_of_abs`: objects
  of any type with an abstraction *function* `α : X → State`; if each object's property follows
  from that of every object whose abstraction is one step on, all objects have it. With the
  objects the frames of the visit map, the recursion of `Fc` unrolled, this is a plain
  well-founded induction on the frames, and the frames needn't be machine configurations.
  `reaches_of_abs` is the special case where the objects are configurations and the property is
  `Rank.Reaches`. `Ltg.step_at k hk y` is edge `k` at the values `y` of its variables.
- **The abstraction lemma** is `fr_step`, one case per edge (34 cases; the two halting edges
  are `nomatch`), each one line: the next frame, and `edge k [values]`, a local macro for
  `step_at k (by decide) y` with `simp +arith` over the graph, `Aff.eval`, `dotL`, `Fr.abs`,
  `cells` and `cells_append`. The frames are `v1 r`, `v2 r`, `v4 x r` (a visit by its first
  gap), `s u` (`strip3` under way), `fs p a g` (`Fc` under way, every gap written a 3 that
  `strip3` drops) and `fd x w p a g` (`Fc` once it has written `x + 4` and then `w`); `Fr.abs`
  counts lists as gaps and cells, `Fr.P` says what the frame's run of the map gives. The only
  semantic lemmas are `R_step` (a bounce, from `fbounce` and `fc_strip`) and the base cases
  from `front_base`.
- Pitfall met: `Fc p (a + 2) g` does not reduce by `whnf` (the match splits on `g` first), so
  `cases hy` fails on it; `rw [fc_two] at hy` first.

**Cost, against the hand measure** (`set_option profiler` over the section, the rank check
excluded):

| | hand-written lines | generated lines | elaboration | kernel |
|---|---|---|---|---|
| hand measure (`mu`) | 156 | – | 0.63 s | 0.10 s |
| certificate + `fr_step` | 144 (56 of them `fr_step`) | 61 (`Term/T26Visit.lean`) | 1.79 s (0.98 s `simp +arith`) | 0.18 s + 0.31 s |

So on T26 the certificate route costs about what the hand measure cost, in lines and in
seconds. What it removes is finding the measure: `utmost ltg` takes 1 ms. Every line of the
144 is mechanical once the visit map is written as a recursive function, so the lines are the
thing to generate (§8).

## 8. `ltg_edge`: the abstraction lemma's step as one line [lean]

`Utmost.Ltg` now has the tactic `ltg_edge k y [G, l₁, …]`: the goal `Step G s t` by edge `k`
at the variable values `y` (`step_at k (by decide) y`), both state equations by `simp +arith`
with `Aff.eval`, `dotL` and the lemmas given (the graph's definition and the abstraction's
equations). T26's local `edge` macro is now a one-line wrapper of it, and the batch is
unchanged (`lake build Term BlocksBatch MacroTests`, 31 jobs; `T26.decided` axioms
`[propext, Quot.sound]`). Pitfall met twice: inside a syntax quotation a `<;>` followed by a
line break and an indented `simp` does not parse ("unexpected token '+'"), so the macro body
stays on one line.

So what another lane writes for a visit map that is already a recursive function is: the frame
type (one constructor per call site of the recursion, with the lists it carries), `abs` (counts
of those lists, in the order of the `.ltg` node's quantities), `P` (what the frame's run gives),
and one case per edge, `h (.next …) (by ltg_edge k [values])`, plus the semantic step lemmas
the cases need. The values are the edge's variables in order of first appearance in its source
pattern.

## 9. The open holes: where the cost is [ran, hand]

I went through the vsurvey rows that are still open and no lane holds, looking for one where
the visit map is short enough to write down and only the measure is missing. None is: on every
one I looked at, the visit map is the expensive part and the measure is not.

- **Visit maps are recursions, not finite rule sets.** `term2/rules.py` splits each sampled
  visit pair into `p u -> p' u` (`u` the untouched far end), with runs of 2 or more as
  variables. The number of distinct shapes grows with the word: #8 has 8 at 10 cells and 23 at
  12, and the others run 10 to 60 at 10 cells (#22 6, #27 7, #10 9, #21 12). That is what a
  nested zigzag looks like at the macro level, so an LTG from the visit map needs the zigzag
  written as a recursion first, as T26's `Fc` was by the blocks lane before any certificate.
- **Few-tier chains are short but not all chains are bounded.** vsurvey's `chain` column (2 to 6
  in the few tier) is the longest sampled chain. For #22 the exhaustive longest chain grows
  with the word: 1, 2, 2, 2, 3, 3, 4, 4, 4, 5, 6, 6, 6, 7, 7, 7, 8 visits for words of 2 to 18
  cells (`term2/chain22.py`, 40 s). So there the cross-visit measure is needed too.

**#22 `1LA0LB_0LC---_1LA0RD_0RD1RC`** (growing tier, `C:.*01[0]` exempt, a 5-level rank; no
lane). Write a visit as its gaps, nearest first: the word left of `C` is `1 0^g1 1 0^g2 1 …`,
and the exemption is `g1 >= 1`. [hand, checked]

- *The left pass.* The visit's first two steps write the frontier 1 and erase the first 1, and
  `B` enters `g1`. On a gap `g >= 2`, `B`, `C` and then `A` turn `0^g 1` (nearest first) into
  `0 1^(g-1) 0` and `B` enters the next gap. A gap 0 halts (`B` on 1), a gap 1 turns (`C` on the
  1, erased, `D` to the right), and the end of the word is the left cycler `A:[0].*`.
- *The right pass.* `D` passes 0s; on a 1 it keeps it and `C` erases the next, so a run `1^r`
  becomes `(10)^(r/2)` when `r` is even and `D` goes on, and when `r` is odd `C` stands on the 0
  after it and turns left. The runs are the converted gaps, `r = g - 1`: the pass crosses odd
  gaps and turns at the first even one, counted from the turn.
- *The clean visit*, every gap before the first gap 1 odd and at least 3:
  `[o1, …, oj, 1, a, r…] -> [I(o1), …, I(oj), a + 3, r…]`, with `I(2k + 1) = [3, 1^(k-1)]`, and
  `[o1, …, oj, 1] -> [I(o1), …, I(oj)]`. `D` reaches the frontier 1 and `C` lands on the blank
  beyond it, which is the next visit. It matches the simulator on all 1,795 clean gap lists of
  up to 4 gaps of at most 9 (`term2/clean22.py 4 9`, no mismatch). `3` is a fixed point
  (`I(3) = 3`), so a prefix `3^p` is inert, as `[2, 6^k]` is in #34: `[3^p, 1, a, …] ->
  [3^p, a + 3, …]`.
- *Non-clean visits* (an even gap before the first 1) zigzag at that gap. To 3 gaps of at most
  16, 3,406 enter the left cycler and 495 halt, but some with an even gap of 8 or more return to a
  visit: `[8, 5, 1] -> [1, 3, 1, 1, 1]`, `[16, 1, a] -> [1, 3, 1, 1, 4, 1, a + 3]`,
  `[16, 12, 1] -> [1, 3, 1, 1, 4, 1, 1, 3, 1, 1]` (`term2/nc22.py 3 16`). No closed form yet; the
  zigzag reads into the images of the odd gaps beyond it, so it is not a prefix substitution.
- *No additive potential ranks even the clean map.* Suppose `Φ = Σ φ(g_i)` over the gaps, with
  `φ` any function to ℕ, fell at every clean visit. With `j = 1, o1 = 3` the visit is
  `[3, 1, a] -> [3, a + 3]`, so `φ(a + 3) < φ(1) + φ(a)` for every `a`, and by induction
  `φ(3 + 6s) < φ(3) + 2s·φ(1)`. With `o1 = 6s + 3`, `k = 3s + 1`, and `a = 0` the visit is
  `[6s + 3, 1, 0] -> [3, 1^(3s), 3]`, so `φ(3) + 3s·φ(1) + φ(3) < φ(6s + 3) + φ(1) + φ(0)
  < φ(3) + (2s + 1)·φ(1) + φ(0)`, that is `φ(3) + (s - 1)·φ(1) < φ(0)` for every `s`, which forces
  `φ(1) = 0`; then `φ(a + 3) < φ(a)` for every `a`, an infinite descent in ℕ. So a measure for
  #22 has to see positions (where the inert prefix ends, as #34's `V` does), and the LTG has to
  carry them as frames.

**T20's `Mc`** is the one open hole whose visit map is already in Lean (`Gliders/T20.lean`:
`Mc` with `mc_sound`) and only termination is open, so it is the natural consumer of `Ltg.ind`.
But what is open there is the streak race of `4x2-gliders2.md` §9: wall moves grow slowly with
the input, and a bound needs a quantity on wakes that each returning excursion lowers. Counts of
`L` and `R` don't see it (the lane's own reading, and the same reason as above: the wake's
position in `L` matters). Not attempted beyond reading.

**How this fits with `MacroGraph`.** `Graph.abs_step` is `reaches_of_abs`'s step hypothesis for
a macro graph's nodes, so where a node graph's `ltg` is well founded, `hE` needs no hand step
lemma at all; that is macro2's run-length route. The route here takes a visit map that a lane
has written as a recursive function over lists (T26's `Fc`, #34's excursions, #22's zigzag once
someone writes it) and costs one `ltg_edge` line per edge. The two meet at `Ltg.Step`: either can
feed `wf_of_check`.
