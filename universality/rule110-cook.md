# Rule 110 from finite configurations: Cook's construction as a spec

Started 2026-12-28. Lane: the literature on Rule 110 from a quiescent
(all-0) background, Cook's construction written down concretely for one
fixed universal cyclic tag program (streams as cell strings, periods,
phases, constraints), and a bench the sibling lanes (left front, right
wall, halting + TM/Lean) can test gadgets against. Companion to
[`no-shuttle.md`](no-shuttle.md) §7 (`R110F`).

Scripts and bench: [`scripts/rule110/cook/`](scripts/rule110/cook/).
Marks: **[ran]**, **[hand]**, **[read]** (from a source opened here),
**[open]**, **[dead]**.

## Log (appended as work proceeds)

- Read `no-shuttle.md` in full (the brief's probes come from §1 and §7).
- Cook 2009 (*A concrete view of Rule 110 computation*, EPTCS 1:31–55,
  arXiv:0906.3248) **[read]**: §1.4 is an explicit compiler. The `t = 0` row
  is glued from twelve space-time *blocks* `A`–`L` (Figs. 1–2), each a
  region of a Rule 110 evolution bounded by two zig-zag seams; blocks `A`, `B`
  repeat every 3 rows, the rest every 30 (`C` is the one non-periodic
  block, holding the marked `t = 0` row). Gluing: keep the phase of the seam
  where the `t = 0` row crosses it; that phase picks the row of the next
  block. The sequences:
  - **central** (the CT tape, as *moving data*): `C`, then `ED` per `N` and
    `FD` per `Y`, with the last `D` changed to `G` (the prepared leader).
    `NNYN` → `CEDEDFDEG`.
  - **right, periodic** (the appendant list): per appendant `Y` → `II`,
    `N` → `IJ`, the first `I` → `KH`; an empty appendant → `L`; then the
    first `K` moves to the very end. `{YN, NYYN, ∅, ∅}` →
    `HIIJKHJIIIIIJLLK`. (`H` primary component, `I`/`J` standard
    components at two spacings, `K` raw leader, `L` raw short leader.)
  - **left, periodic** (ossifiers): `[A]^v B [A]^13 B [A]^11 B [A]^12 B`,
    `v = 76·#Y + 80·#N + 60·#nonempty + 43·#empty` over all appendants. Each
    `B` holds one `A4`; `A` is pure ether. The bit sequence goes through the
    block sequence three times before it repeats (phase mod 3).
  - Every appendant's length must be a multiple of 6 (unless it is always
    appended): even so the leader after a rejected appendant hits the next
    tape symbol right (Fig. 11y), a multiple of 3 so the invisibles pass the
    ossifiers (Fig. 8o). The conversion: 5 `N` after every symbol, 5 empty
    appendants after every appendant, the tape expanded likewise.
  - `v` assumes at least one nonempty appendant is appended per cycle (true
    of the TM → tag → CT compilation); otherwise an ossifier hits tape
    data. Halting: the compiled tag system stops appending when the TM
    halts, so an ossifier's `A4`s eventually hit tape data and make an `F`
    glider (Fig. 12z), "if and only if the Turing machine halts"; the
    first-time spatial word is `01101001101000`, the time word at one cell
    `110101010111111`.
  - The figures are bitmaps at one pixel per cell (grey outside the block,
    a lighter grey marking the `t = 0` row of `C`), so the blocks can be
    read exactly from the PDF **[ran]**. Checked against the rule: image
    row `y - 1` is Rule 110 of row `y` everywhere inside every block, so
    **time runs upward** in Cook's figures (0 mismatches in 270k cells).
