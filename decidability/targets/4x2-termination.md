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
