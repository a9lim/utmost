# Rule 110 from finite rows: where the program comes from

Started 2026-12-28. Lane: in a finite-row Rule 110 construction for
`R110.Universal R110.eventD`, where does the program (Cook's appendant
table, or whatever replaces it) come from? Cook's layout needs two endless
supplies, ossifiers from the left and the table from the right; a finite
row has one engine (the left front, a fixed `A^5` stream or nothing), a
passive wall, and finitely many copies of anything. This lane looks for a
layout in which the program needs only finitely many copies (made by the
computation, or read from a region it revisits), an exact obstruction, or a
published construction. Background: [`rule110-cook.md`](rule110-cook.md),
[`rule110-left.md`](rule110-left.md), [`rule110-wall.md`](rule110-wall.md),
[`rule110-swap.md`](rule110-swap.md), [`rule110-engine.md`](rule110-engine.md),
[`rule110-eventd.md`](rule110-eventd.md); sibling `rule110-source.md`
(single-`A` sources, class arithmetic `phi mod 84`).

Scripts: [`scripts/rule110/program/`](scripts/rule110/program/) (they import
the swap lane's `st.py`, `catalog.py`).
Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.

## Log (appended as work proceeds)

- Read the sibling notes above, `R110.lean` (`Universal`, `Valid`),
  `R110D63.lean` (`eventD`), and the swap lane's `st.py`/`catalog.py`.
- Literature check started through Gemini (prompt in the scratchpad; result
  below when it lands).
