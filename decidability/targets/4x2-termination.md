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
