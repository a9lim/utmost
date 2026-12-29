# Prior art since 2025: what's posted outside journals (prior-art lane, 2026-12-28)

What this lane looked for: standard small UTMs at or below the antichain
`(13, 2)`, `(8, 3)`, `(5, 4)`, `(4, 5)`, `(3, 8)`, `(2, 13)`; decidability or
Collatz-like machines in `(4, 2)` (halting from every tape); Rule 110 or any
small CA universal from a finite row on a quiescent background, and Rule 110
guns or converters beyond Martínez et al.'s catalog; Watanabe's 1972 `(7, 3)`.

Marks: **[read]** I opened the source myself; **[summary]** only a search
tool's summary (Gemini via `gaslamp gemini`, Grok via `gaslamp grok`);
**[ran]** simulated here.

## Findings (newest first within each topic)

### Standard UTMs

- **No standard UTM claimed at or below the antichain, or at any cell that
  would move it** (Gemini job `gm-20261228-183850-5ac0`, which says it opened
  esolangs, SE API, bbchallenge wiki and forum, Michel's pages, arXiv,
  Zenodo, OpenAlex, GitHub, HN; Grok job `gk-20261228-183900-68c0` on X).
  **[summary]**, with these checked myself **[read]**:
  - `haskallcurry/UTMs`: last commit `07f5d3c` (2026-12-27 17:37 UTC), the
    one `lean-upstream/` pins; no push since. haskallcurry's other repos
    (`promo`, a fork of qualiascript's Promo language with Busy Beaver
    bounds; `primes`, ...) hold no TMs.
  - esolangs: ais523's contributions through 2026-12-25 hold nothing on
    small UTMs; `Grill Tag`'s 2026-05 edits are a spec typo fix (the `11`
    command appends `01`, PkmnQ/ais523 on `Talk:Grill Tag`); Salpynx's
    `User:Salpynx/2-symbol-tm-conversion` converts ais523's `(2, 14)` to a
    `(107, 2)` by symbol reduction (no record).
  - bbchallenge wiki `Universal Turing Machine` (Elgan65536, 2026-11-20) and
    Wikipedia still list Neary–Woods 2009's antichain `(15,2) ... (2,18)`.
  - Code Golf / CSTheory / CS / MO / Math SE API, 2025–2026: nothing.
- **Michael Schroeder, `U20` and `U21`, `(5, 5)`, standard model, Lean 4**
  **[read]** (U20 paper):
  <https://michaelschroeder.ai/research/U20/U20_Paper.pdf>, Zenodo
  `10.5281/zenodo.23095173`, 2026-10-03; `U21`
  <https://michaelschroeder.ai/research/U21/main.pdf>, Zenodo
  `10.5281/zenodo.22957167`, 2026-09-25. Five states, five symbols, 20
  (U20) / 21 (U21) defined instructions, halting on an undefined pair, blank
  `c`, start `A` at coordinate 0. Claimed "improves on ... Rogozhin and ...
  Neary and Woods which use 22". Not a direct TM-to-TM simulator through a
  tag system: a **direct compiler** driving a queue of unary addresses
  (`b^n X`), empty calls adding offsets, with the program periodically
  re-copied ("refresh") so time is `O((t+1)(n+t+1)^2)`. Dominated by
  `(5, 4)` and `(4, 5)`; on instruction count it ties nothing on our
  antichain (`(4, 5)` has 19 + halt). U20's table (Table 1, symbols
  `g b X c d`, blank `c`):

  | read | A | B | C | D | E |
  |---|---|---|---|---|---|
  | g | bLA | gRA | bLC | gRB | – |
  | b | gLA | gRB | dRE | gRD | gRC |
  | X | cRB | cRB | XRC | cRD | gRA |
  | c | XLA | bLC | XLC | XLC | – |
  | d | bLA | – | bLD | – | – |

  Its §11 also says: "Watanabe reported a 21-rule 7 × 3 machine [the 1972
  IPSJ paper], but Neary and Woods state that they could not locate its
  construction and infer, rather than verify, that it is semiweak [SOFSEM
  2012 survey, §3.1, footnote 3]."
- Adjacent, other models **[summary]**: Yokoyama, *On Small Universal
  Reversible Turing Machines*, arXiv:2611.00153 (2026-10-30), reversible
  TMs, antichain `(3,600) ... (85,2)`, halting decidable for ≤ 2-state RTMs;
  wraitii's `UT6` (esolangs, 2026-11-22), a 6-symbol universal 2-tag system
  halting on exact queue repetition, Lean-verified.

### X (Grok, `gk-20261228-183900-68c0`) **[summary]**

- Every new-machine claim on X since 2025 is in the a9 / haskallcurry /
  Madison threads of 2026-12-25..27, all already in the repo. Madison
  (2026-12-27): "i personally feel like (6,2) is def possible" (no
  machine). Nothing from ais523, bbchallenge, Ligocki, mxdys on small UTMs.
- Mira (`@_Mira___Mira_`, 2026-12-06): "This 6-state Turing Machine halts
  on every unary input, but Peano Arithmetic cannot prove this", with
  machines for 2–5 symbols promised (not checked yet).
- avocardio/rule110-universal (2026-12-28, `@conv4d`): a Lean 4 proof of
  Cook's theorem (periodic backgrounds, not finite rows).

## Log

- 2026-12-28: started. Read STATUS, README, `no-shuttle.md` §5,
  `7x3-variants.md` §7, `rule110-cook.md` literature log (the Gemini scan of
  job `gm-20261228-173712-4ec7` already covered Rule 110 literature to 2025).
