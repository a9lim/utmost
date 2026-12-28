# Non-tag universal systems as a route to the frontier

2026-12-28. Lane: universal systems that are not tag systems (generalized
Collatz functions, FRACTRAN, counter machines, Post canonical systems) as a
route to `(12, 2)`, `(7, 3)`, `(5, 4)`, `(3, 7)`, `(2, 12)` or below.

Marks: **[ran]** checked by a script under `scripts/collatz/`; **[hand]**
argued by hand; **[read]** from a source opened here; **[open]**.

## Log (appended as work proceeds)

- Start. Read AGENTS.md, STATUS.md (Track 2), universality/README.md,
  paradigms/README.md, design.md 3.7 (a single streaming pass over a cyclic
  program gives `U floor(n/m) + c(n mod m)`, one slope for every residue).
- Literature pulled into `collatz-lit/` (not committed as PDFs): Schroeder,
  *Universal computation with 144 residue classes* (2026-09-28, Zenodo
  10.5281/zenodo.23018009, with a Lean 4 proof), and Lagarias's annotated
  3x+1 bibliography II (arXiv math/0608208) for Kurtz–Simon, Lehtonen,
  Margenstern and Michel. **[read]**
  - Smallest known universal generalized Collatz function (GCF): modulus
    **144**, 140 working rows, coefficients up to **524,261**, halting rows
    43 and 139 (Schroeder). Before it, Kaščák 1992: modulus 396. Both are
    compiled from a fixed universal register machine (Gregušová–Korec's
    32-instruction reduction; seven interpreter registers).
  - Lehtonen 2008: `x/2` on evens and `3x + t` (`t` in −9..9) on odd `x` in
    recursive sets `A_t` — not residue classes, so not a GCF and no help
    for a machine.
  - Michel 2004: the Collatz-like machines on the decidable side all iterate
    *one-slope* maps, e.g. the `(2, 4)` one iterates
    `g(3k + r, b) = (5k + c, b')`, slope 5/3 on every branch.
