# Rule 110 on finite rows: one dependency map for `Universal eventD`

Started 2026-12-29. Lane: architecture by reasoning. One map of what a
finite-row construction for `R110.Universal R110.eventD` needs, with what
supplies each part in Cook's layout and in the swapped one, and the status
of every closure; then routes the map shows nobody examined, and whether an
impossibility (full or partial) can be stated exactly. Background: the
thirteen sibling notes `rule110-{cook,left,wall,swap,passes,ends,engine,
detectors,eventd,halt,source,program,supply}.md`.

Scripts: [`scripts/rule110/map/`](scripts/rule110/map/).
Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.
Where a mark cites a sibling note, the status is that note's.

## Where it stands (2026-12-29, being written)

(filled in as the map settles)

## Log (appended as work proceeds)

- Read all thirteen sibling notes, `R110.lean` (`Universal`, `Valid`),
  `R110D63.lean` (`eventD`) and `Utmost/Universality.lean`.
- **The interface has no computability field [hand].** `Universal E` asks
  for a function `encode` and a proof; nothing in the type makes `encode`
  computable. The project's convention (`#print axioms` showing only
  `propext`, `Quot.sound`) is what rules out the classical inhabitant
  `encode M q t := if HaltsFrom M q t then r₁ else r₀` (with `r₁` a row
  that fires `eventD` and `r₀` one proved never to). Worth keeping in mind
  when the witness lands; it changes nothing in the CA question.
