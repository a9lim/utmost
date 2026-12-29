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
- **Every crossing pushes a `C` right [ran]** (`swap/cat_run.py
  C1,C2,C3 Ebar,F,E1,E2,E3`, 0.2 s). The crossings that exist and the
  displacement of the `C` (canonical mod `(7, 0)`): `Ebar/C1` +7 or +13,
  `Ebar/C2` +7, `F/C1` +15, `F/C2` +13; `C3` is crossed by nothing. The
  one reaction that keeps a `C` and moves it left is `C2 + E3 -> Bbar F C2
  A4` (`C2` at `(3, -15)`), which is not a crossing: it reflects an `A^4`
  to the right and sends `Bbar F` on to the left. Right-movers cross no `C`
  (wall lane). So a program kept in place as `C`s can be read by crossings,
  but each read moves it at least 7 cells toward the wall, and a program
  read without bound walks into the wall. Reads that consume and rebuild a
  `C` (the `C2` loop's turn) put the rebuilt `C` at a fixed offset from the
  `A` that rebuilt it (source lane: one class per collision), which erases
  the stored phase. Kept in place, a program is read finitely often, or
  rebuilt from the stream with its own content lost.
- Other partial mirrors in the same run, all consuming or changing the `C`:
  `C2 + E1 -> Ebar C1 A`, `C1 + E1 -> Ebar F A`, `C3 + E1 -> G1 A`,
  `C1 + Ebar -> A^5` (`A~w2`), `C1 + Ebar -> B B A`, `C2 + E2 -> Ebar C1`,
  `C1 + E2 -> Ebar F`, `C3 + E3 -> Ebar D1`.
