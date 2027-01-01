# (4, 2): how much of the proof can be unified (2026-12-31)

Question (a9, 2026-12-31): what clean-up is left, and how much of the `(4, 2)` proof can sit on a
few general theorems? Five readers each took a slice of `lean/Decidability/M4N2/`. Their notes
are in `decidability/docket4x2/unify/` (`narrow.md`, `counters.md`, `heavy.md`, `gliders.md`,
`few.md`), one entry per machine, each marked with what was read in a proof body and what was
inferred from docstrings and notes. The line counts below are their estimates, good to about
±25%. The first real port attempt (#31, below) shows they lean optimistic.

Marks: [ran], [read], [lean], [est], [open].

## 1. Where the proof is

| layer | size | already generic? |
|---|---|---|
| class enumeration and fold-in (`Core`, `ByCore`, chunks on jobe) | emitted | yes |
| emitted batches (Extent ×11, `Cell`-checked ×10, Walk, WalkW, Trail, Span) | 1,200 machines | yes: one checker per family |
| hand proofs in `lean/Decidability/M4N2/` | 79k lines, 90 `decided` theorems plus reductions of open holes | this note |

[read] The emitted side is unified at the checker and duplicated only in bookkeeping:
- Sweep, Refine, Everywhere, Defect, Bounce, Movers, WalkA, Counter, Counters4 and Frontier all emit
  certificates for `Utmost.Cell` and differ only in how the certificates were found.
- The eleven Extent batches run on four checkers (`Extent`, `ExtentLex`, `ExtentEsc`,
  `ExtentRep`; 5.4k lines).
- One batch root, lakefile entry and proved TSV per checker, in place of one per search recipe,
  would take about 25 batch roots down to about 5.

`Extent` and `Calls` are two forms of one idea: visits on words classified by a reverse
automaton, with a measure that falls at sub-visits. Extent's tables come from a search and
its outcomes are abstract words; a `Calls` grammar returns exact words. [est] A single visit
framework with two front ends is the natural end state.

## 2. Hand proofs by slice [est]

| slice | now | `Calls` as it was | with the extensions of §4 |
|---|---|---|---|
| Narrow, GapScan, BDScan, CDScan | 14,759 | 12,200 | 10,400 |
| Counters, Blocks, Seas | 17,040 | 13,100 | 12,300 |
| Heavy, Hard, Docket | 15,554 | — | 10,800 (8,000 if #62's generated orbit is replaced) |
| Gliders, Crawlers, Zigzags, Growing, Extend | 12,386 | — | 8,650 |
| Few, Few2, Few6, Bouncers, Halters | 19,068 | 14,900 | 9,000 |
| **total** | **78,807** | | **~51,000** |

In almost every proof the scan layer (step lemmas, scan soundness, scan totality) is the part
`Calls` removes. The outer layer (restart, frontier, pass-to-pass measure) is usually the
larger part.

## 3. Clean-up that needs no `Calls` [read]

1. **Exempt-frontier glue:**
   - `blank_of_classR/L`, `machineExempt_spec` and `exempt_settles` are copied in 28 files,
     word for word in B3–B6 apart from class counts.
   - One theorem in `Utmost/Exempt.lean` would do, about 2,000–2,500 lines repo-wide.
   - [ran] `Utmost/ExemptGlue.lean` (`exempt_frontierR/L`, `_at` forms), in 25 files. Classes
     outside the frontier form (a `1*` side, a non-blank far side) stay, about 15 files.
     Log: `docket4x2/unify/cleanup-kit.md`.
2. **Step kit:**
   - `hs`, `g_same`, `settles_run`, the `step_XY` lemmas by `cases l <;> rfl`, and per-state
     views sit in 17–21 files, at 45–80 lines each.
   - `Macro` already does this symbolically, yet H2, H4, BinCounter, S1, S4, T25 and Nested
     don't import it.
   - [ran] `Utmost/Steps.lean` (`Reaches.stepL/stepR` by `rfl` on the table entry,
     `Rank.Reaches.back`, `.runs`, `.same`), fully in 15 files and `hs` only in 6.
3. **Left continuation:**
   - Each of these files ends the same way: a `Left l` / `Right r` structure, induction on the
     unprocessed half-tape, a blank-end base case and a dispatch over states. 33 files have it,
     at 60–170 lines each. #17's port left it unchanged (167 lines).
   - A generic driver would take it: a finite crossing table, the scan's
     `settles_or_returns` as oracle, and a hypothesis for the blank end. `Utmost.Local`'s
     `reaches_of_blank_right` does this induction, and only `Docket/Zigzag1` uses it.
   - [ran] Done as `Calls.settles_left`. The crossings are `Prog`s checked by `link`
     (`4x2-calls.md` §9), and #17 and #31 use it. The other 31 files would need their scans
     on `Calls` first, or a crossing format that calls a scan given as a hypothesis.
4. **Orbit lemma:** "`run M n (f a) = f (s a)` with `n > 0` never halts" is re-proved as
   `endless`, `drift_runs` and `forever` in about 16 files. DScan's `forever` is the general
   statement and could move to `Utmost/`.
   - [ran] `Utmost/Orbit.lean` (`not_halted_of_orbit`, `_of_period`, `not_halts_of_orbit`),
     in 12 files. Loops indexed by a predicate (N53, N54/N65, N57, T14, T1) stay.
5. **Dead routes:**
   - `Utmost/WallReturn.lean` (697 lines) feeds only #7's conditional `decided_of_wall` and
     `decided_of_wall000`, and #7 is decided another way (checked by grep).
   - The superseded `Depth` routes in H7, H21, H29 and H63, plus `Heavy/Depth.lean`, come to
     about 470 lines.
   - [ran] All removed, −1,139 lines. Log: `docket4x2/unify/cleanup-dedupe.md`.
6. **Near-duplicates:**
   - T22/T23: about 725 common lines; the machines differ only in `D0`.
   - #26/#65: identical `Decided.lean` up to one line.
   - `Ret`/`Hlt`/`ret_*` copied verbatim in H44, H40 and H18.
   - Free5/Free6 differ in 153 lines.
   - The `count` skeleton repeats in `Hard/M18`, CounterA and CounterB.
   - Four machine-free helpers belong in `Utmost/`: #28's detour simulation (from #34), T18's
     `Reach`/`Good` (next to `SpanBound`), and T11/T12's DFA return count.
   - [ran] Done:
     - T22/T23 share `Zigzags/T22T23.lean` (−394);
     - Free5/Free6 share `Hard/Free56.lean` (−318);
     - `Ret`/`Hlt` are in `Heavy/Wall.lean` (−109);
     - #28 is on `halts_iff_of_simulation` (−32).
   - Skipped, each for about 10–30 lines or no second user: #26/#65, the `count` skeleton,
     T18's helpers and T11/T12's. Reasons are in the dedupe log.

## 4. Extensions of `Calls`, by reach

[lean] Done on 2026-12-31 (`lean/Utmost/Calls.lean`; #17 rebuilt on it):
- **Signed credits.** A `Table` entry is an `Int`, so an answer may cost more than its input.
  Every reader ranked this first; 14+ proofs need it (growth lemmas, credits stored as offsets
  such as `credit − 16` in #31 or `1024 + d` in T9).
- **`jump pre k`.** A tail restart on the same left tape, whose outcome is the caller's (#31's
  `again`, frontier restarts). `ok` checks that the callee's bounds carry over to the caller's
  table.
- **`Auto.bonus`.** A bonus by the state of the whole word, counted in the measure that calls
  and jumps must lower but not in the bounded cost (#31, #36, #27, #23).
- **`none`.** A continuation no word reaches (#12, #8, #13, inferred grammars).

Not done, unless marked:
1. **Several frames.** [ran: in `Calls`, no user yet; `4x2-calls.md` §9] These are scans with different start states or synchronization points
   that call each other. About 25 proofs: the bouncers, H1, H6, H6s, F15, #25, #44/#40/#18,
   #63, Zigzag6, #53, #57, T5, T14, T2. With a mirrored frame, the left continuation of §3.3
   becomes data too.
   - [ran] #31 needs this as well, which the reader missed. Its scans synchronize at a point
     that depends on the word's first cell: A on a 1 before a word starting with 0, B on a 0
     otherwise. After `I O` the caller enters the callee's run in the middle.
   - One frame can still carry #31, either by inlining the `I O` rules into two calls or by a
     product automaton (state = colour of the tail × first letter). The first keeps the old
     credit table verbatim only with the product automaton.
   - [ran] Neither was needed. A frame that starts one step later, at A past the 1 that B
     writes, lies on every call path, so #31 is on one frame with its credit table verbatim.
     A two-frame #31 built first.
2. **A per-pass rank for the outer iteration.** The pass (bounce, visit, wall restart) is data,
   with a two-sided, lexicographic weighted-automaton rank over product states. It would cover
   B1–B6, H1, F20's wall, F4, F1, T2, T5, G39, T10, T16, T25 and S3.
   - Their restarts *are* finite-state additive once a weightless riding pad
     (`(000)^k`, `(01)^k`, …) is set aside. This is a different kind from #21 and #38's
     (`4x2-calls.md` §7).
3. **Lexicographic pairs of tables** (#23, #30, #34, #1, #16, S1, S4, T13): the first component
   is often itself a small automaton, such as the count of `00` pairs.
4. **Smaller ones:**
   - exit leaves that carry the word (T10, T16, T26, S4, BinCounter);
   - automata read from the head's end, or a frame context of any number of pad blocks;
   - a prefix evaluator for `Prog`, which would turn block-commutation lemmas and derivation
     certificates (#34, #54–#56, #65, #38, #43, #53) into `decide` checks. #53's `Stream`
     already has one.

## 5. A lead on the open holes [est] [open]

Three readers found, independently, proofs that rank a restart iteration by a cost on a
*stack of pending passes* rather than on the word:
- #63 (`Context`/`Atoms`/`Termination`, about 400 lines);
- #50, #55 and #56 (weighted stacks of pending tests);
- AT2's suffix-pattern closure.

This is the one kind of outer argument in the closed proofs that is neither length nor an
additive word cost. So it is the obvious candidate for #21's `Round` and #38's `Jump`, where
additive costs fail (`4x2-calls.md` §7). Nobody has tried it there.

## 6. Cost of clean-up against the fold-in

Every hand-proof module folded into the class theorem is imported by a chunk on jobe. A
clean-up commit that touches one means a rebuild of that chunk at the next fold-in, where the
whole class build takes about 101 CPU-hours. Batching clean-up, or waiting for the last holes
as planned (a9, 2026-12-28), keeps that to one rebuild.
