# Working in `utmost`

Companion to `blam`, aimed at closing the gap between **decidable** and
**standard universal** single-tape deterministic Turing machines from both
directions. `README.md` holds the public map and live frontier table;
`docs/STATUS.md` is the single authority for moving progress, verified
antichains, and the open docket.

Read `docs/STATUS.md` and the relevant direction README (`decidability/README.md`
or `universality/README.md`) before starting work.

## Ground rules

- **Lean kernel is the sole bar for moving a table cell.** A cell in `README.md`
  only flips to `D★` or `U★` once a zero-`sorry`, standalone Lean 4 proof in
  `lean/` builds cleanly with `cd lean && lake build` and passes an axiom audit
  (`propext`, `Quot.sound`, and — only in proofs, never in computable deciders
  or encoders — `Classical.choice`). No Mathlib dependency; keep kernel builds
  fast and self-contained.
- **Classes proved by an emitted table have a build of their own.** An
  observation and a call, 2026-12-25. The proofs of `(2, 3)` and `(3, 2)` are
  tables of certificates, 71 MB and 5.6 MB of emitted Lean and 11.5 and 2
  CPU-hours of kernel time, so they are neither committed nor part of the
  default `lake build`: `lean/README.md` gives the command that emits each
  from the certificates in `decidability/data/`, and `lake build M2N3` and
  `lake build M3N2` check them and print the axioms. For those two cells that
  build, at the commit that flips the cell, is what the rule above means by
  `lake build`. Claude made this call while a9 was away; if a9 wants the
  tables committed or in the default build, the cells stand either way and
  only the wiring changes.
- **Strict standard model — no weak-universality loopholes.** Every machine in
  `Utmost.TM m n` runs on a finite-support bi-infinite tape (`Utmost.Tape n`,
  blank symbol `0` outside finite support) with an explicit halting action.
  Weakly or semi-weakly universal constructions (infinite periodic tape
  backgrounds) are out of scope for flipping `U` cells in `README.md`.
- **Single authoritative convention across Rust and Lean:**
  - States are `0 .. m-1` (`A`, `B`, … in standard text format; initial state
    is `0` = `A` unless a theorem quantifies over all states).
  - Symbols are `0 .. n-1` (`0` is always the blank symbol).
  - Moves are `L` (left) and `R` (right); no stay-put move.
  - A transition is either `.halt` or `.step write dir next`.
  - Taking `.halt` transitions `.running q t` to `.halted t` in **one step**
    without modifying the tape. Note: bbchallenge strings like `1RZ` specify a
    write/move on the halting transition; both `---` and `*Z` parse to
    `Action::Halt`, matching bbchallenge halting *step counts* (`BB(2)=6`,
    `BB(3)=21`, `BB(4)=107`, `BB(2,3)=38`, `BB(2,4)=3,932,964`) while leaving
    the final tape unchanged on the halting step.
- **Rust verification bar:** any change to `src/` must pass
  `cargo test --release` (which differential-tests `machine` against
  `reference` and checks known benchmark TMs). Keep the core crate free of
  unnecessary dependencies and keep every simulator total (fuel-bounded,
  typed `Outcome`, never hangs).
- **Use `utmost lean` to emit machine literals.** Never hand-transcribe a
  transition table into Lean when `cargo run --release -- lean <spec>` can emit
  it directly; pin the machine string in a doc comment alongside the Lean def.

## Reasoning before compute

An observation from 2026-12-24, with advice from a9 that followed it. The
first day's work leaned on surveys: every start configuration up to a span,
over whole classes, then searches over what they left. They sized the classes
and found the hard machines. They did not explain any of them, and the runs
kept growing: hours for `(4, 2)` at span 10, then more than ten minutes a
machine for a search whose usual answer was "still open". What changed the
plan that day was a hand analysis of six machines, which showed that their
halting sets are not regular and what kind of proof would work instead.

a9's advice, for every agent here: avoid exhaustive or brute-force searches
and runs longer than about ten minutes; reason through the problem directly
and use Lean. Proof work on `blam` got bogged down the same way. A short
computation as a probe (a trace, a count, one certificate) has been useful
throughout and is a different thing.

## Writing as you go

An observation from 2026-12-25, with a request from a9 that followed it. Seven
subagents were exploring the universality frontier in parallel when a stray
click on the app's "stop all subagents" button ended them, 75 minutes in. A
stopped agent cannot be resumed, its transcript keeps tool calls but not its
reasoning, and none of the seven had yet written a line to its notes file. The
whole stretch, about 16% of a9's usage, left nothing behind.

a9's request, for every agent here: write work down as it goes, partial
progress included. A notes file under `decidability/` or `universality/`,
started at the outset and appended after each finding, dead end or long
stretch of reasoning, costs little and survives a stop, a crash or a context
limit. A brief to a subagent can ask for the same.

## Multi-agent coordination

Multiple agents (Claude, Gemini, GPT) may work in this repo across sessions on
both frontiers:

- Keep exploratory notes, failed attempts, and target-specific proof plans
  inside `decidability/` or `universality/` (never clutter the repo root).
- Put each new cell's Lean formalization in its own module under
  `lean/Decidability/` (e.g. `lean/Decidability/M2N3.lean`, `M4N2.lean`) or
  `lean/Universality/` (e.g. `lean/Universality/M2N17.lean`, `M14N2.lean`), and
  import it from `lean/Decidability.lean` or `lean/Universality.lean` only once
  it builds cleanly with zero `sorry`.
- Before flipping any cell in `README.md`, check:
  1. `cd lean && lake build` succeeds with zero warnings/errors and zero `sorry`.
  2. `#print axioms` on the main theorem shows only standard Lean axioms, and
     the decider/encoder function itself is computable (no `noncomputable`, no
     `Classical.choice` in the executable term).
  3. Update `README.md` (table + key/footnotes) and `docs/STATUS.md` together.
- Do not edit `lean/Utmost/TM.lean` or `lean/Utmost/Halting.lean` definitions
  lightly — every downstream proof depends on them. If you need a new shared
  intermediate model (e.g., `Utmost/TwoTag.lean`, `Utmost/BiTag.lean`,
  `Utmost/Counter.lean`), add it as a clean additive module under `lean/Utmost/`.
