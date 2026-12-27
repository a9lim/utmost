# Working in `utmost`

Companion to [`blam`](https://github.com/a9lim/blam), exploring the frontier
between **decidable** and **standard universal** single-tape deterministic
Turing machines from both directions.

- [`README.md`](README.md) holds the public overview and live `[2, 14]²`
  frontier table.
- [`docs/STATUS.md`](docs/STATUS.md) tracks the active antichains, verified
  proofs, provenance, and open docket.
- [`decidability/README.md`](decidability/README.md),
  [`universality/README.md`](universality/README.md), and
  [`lean/README.md`](lean/README.md) describe each side of the project and the
  Lean formalization.
- [`writeups/frontier.tex`](writeups/frontier.tex) is the LaTeX writeup
  (published at <https://a9l.im/blog/small-turing-machine-frontier>).

## The Turing machine model

Rust (`src/`) and Lean (`lean/Utmost/TM.lean`, `lean/Utmost/Halting.lean`)
share one exact definition of a single-tape deterministic machine `TM m n`:

- **States:** `0 .. m - 1` (`A`, `B`, … in standard text format; `0` = `A`
  is the default start state unless a theorem quantifies over all states).
- **Symbols:** `0 .. n - 1`, where `0` is always the blank symbol.
- **Tape:** Finite-support bi-infinite zipper (`Utmost.Tape n`), implicitly
  blank (`0`) outside finite support.
- **Moves:** `L` (left) and `R` (right); no stay-put move.
- **Transitions:** Either `.halt` or `.step write dir next`. Taking `.halt`
  moves `.running q t` to `.halted t` in **one step** without modifying the
  tape. Standard-format strings parse both `---` and bbchallenge's `*Z`
  notation to `Action::Halt`, matching bbchallenge halting step counts
  (`BB(2) = 6`, `BB(3) = 21`, `BB(4) = 107`, `BB(2, 3) = 38`,
  `BB(2, 4) = 3,932,964`) while leaving the final tape untouched on the
  halting step.

This is the **standard** model of Woods & Neary: finite-support initial tape
on an all-blank background with an explicit halting transition. Semi-weakly
universal machines (one-sided periodic background), weakly universal machines
(two-sided periodic backgrounds), and non-periodic infinite-background
machines (such as Wolfram's `(2, 3)`) are distinct models and do not establish
standard universality in `README.md`.

## Verification, builds, and table marks

### Lean 4 (`lean/`)

The formalization is standalone Lean 4 (`lean/lean-toolchain`, currently
`v4.32.2`), with no Mathlib dependency and zero `sorry`.

- **Default build:** `cd lean && lake build` checks `Utmost`, `Decidability`,
  and `Universality` (~184 jobs, ~8–9 CPU-minutes from scratch on Linux).
- **Axioms and computability:** Executable deciders (`DecidedBy`) and UTM
  encoders (`UniformUTMWitness`, `StandardUTMWitness`) are written computably
  (depending only on `propext` and `Quot.sound`); proofs occasionally use
  `Classical.choice`. `#print axioms` is the standard sanity check.
- **Emitted class tables (`M2N3`, `M3N2`, `M3N2Core`):** The decidability
  proofs of `(2, 3)` and `(3, 2)` are large emitted certificate tables (71 MB /
  11.5 CPU-hours and 5.6 MB / 2 CPU-hours), so they are generated
  deterministically from `decidability/data/*.txt.gz` rather than committed or
  included in the default `lake build`. [`lean/README.md`](lean/README.md) has
  the exact emission and Lake commands (`lake build M2N3`, `lake build M3N2`,
  `lake build M3N2Core`).

### Lean 4 with Mathlib (`lean-upstream/`)

A second Lake package (Lean `v4.37.0`, Mathlib `v4.37.0`), added on
2026-12-27 when a9 suggested using haskallcurry's `(13, 2)` proof as
published in place of carrying it over. It requires `haskallcurry/UTMs` at
one commit, builds it, and joins its theorem to `Utmost.TM 13 2`
(`Upstream/Join.lean`, `Upstream/M13N2.lean`); [`lean-upstream/README.md`](lean-upstream/README.md)
has the statements and the build.

- **Build:** `cd lean-upstream && lake exe cache get && lake build` (2,686
  jobs; about a minute on the M5 Max once Mathlib's cache is down; `.lake/`
  is 7.9 GB).
- **It is not a Lake dependency of `lean/`, nor `lean/` of it.** The package
  compiles three files of `lean/Utmost/` itself (`srcDir = "../lean"`). As a
  path dependency, a build under `v4.37.0` would have rebuilt
  `lean/.lake/build`, the 11.5 CPU-hour `M2N3` table with it.
- **The witness there is `noncomputable`**, and its axioms include
  `Classical.choice`: upstream chooses the layout of a simulated machine
  from an existence proof. `words_complete` (RE-completeness under primitive
  recursive reductions, on Mathlib's definitions) is the statement that
  carries the computability.

### Rust (`src/`)

The Rust crate (`utmost` on crates.io) has zero external dependencies and
packs only `src/`, `Cargo.toml`, `README.md`, and `LICENSE`.

- `cargo test --release` runs 92 tests including differential testing of the
  fast simulator (`machine.rs`) against the naive spec (`reference.rs`),
  symmetry enumeration, certificate search/checkers, and benchmark UTMs. One
  of them holds `utmost table` to the table of `README.md` cell for cell, so
  a change of mark goes into both (`frontier_mark` in `src/main.rs`).
- Every simulator in `src/` is fuel-bounded and returns a typed outcome rather
  than hanging.
- GitHub Actions CI (`.github/workflows/ci.yml`, Rust-only) checks
  `cargo fmt --all --check`, `cargo clippy --all-targets -- -D warnings`,
  `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps`, `cargo package --list`,
  and `cargo test --release`.
- `utmost lean <spec>` emits Lean transition-table literals directly from
  standard-format strings; pinning the standard string in a doc comment beside
  the Lean `def` makes tables easy to cross-check and avoids transcription
  typos.

### Frontier table marks (`README.md`)

In the `[2, 14]²` table, `★` marks cells proved for the first time here
(`D★`, `U★`), `✓` marks previously known machines or claims directly
Lean-verified here (`D✓`, `C✓`, `U✓`; for `(13, 2)` the proof verified is
its author's, built in `lean-upstream/`), `U·` marks cells implied by a
Lean-verified universal cell via monotonicity, `U` marks literature-only
standard UTMs, and `C!` marks open cells dominating a `C✓` halting `3x+1`
machine.

## Codebase structure and coupling

- `lean/Utmost/TM.lean` and `lean/Utmost/Halting.lean` sit underneath every
  downstream proof; editing their core definitions invalidates the whole
  build. Shared intermediate models (`TwoTag`, `BiTag`, `GeneraTag`,
  `GrillTag`, `GrillTagSpaced`, `NearyWoods`, `WordQueue`, `BitQueue`) and decidability families live
  as standalone additive modules under `lean/Utmost/`.
- Per-cell proofs live in their own modules under `lean/Decidability/` (and
  `lean/Decidability/Collatz/`) or `lean/Universality/`, imported by
  `lean/Decidability.lean` or `lean/Universality.lean`.
- Exploratory notes, dead ends, proof plans, and scratch scripts live under
  `decidability/` and `universality/` (leaving the repo root uncluttered
  across multi-agent sessions).

## Notes from earlier sessions

- **Reasoning vs. brute-force compute (2026-12-24):** Early work leaned on
  wide-span surveys and multi-hour searches that sized classes without
  explaining the hard machines. Hand analysis of six `(2, 3)` machines
  revealed that four had non-regular halting sets, which unlocked the
  attractor + weighted-automaton rank architecture that settled `(2, 3)` and
  `(3, 2)`. Short computational probes (a trace, a count, one certificate, a
  few seconds to a few minutes) have consistently paid off far more than
  long exhaustive runs.
- **Writing partial progress down (2026-12-25):** Seven parallel subagents
  exploring the universality frontier were ended 75 minutes in by a stray
  click on "stop all subagents"; none had written to a notes file yet, so all
  their reasoning was lost. Appending findings and dead ends to a notes file
  under `decidability/` or `universality/` as work goes survives stops,
  crashes, and context limits.
- **Where small-TM prior art actually lives (2026-12-25–26):** Standard
  academic web searches missed ais523's 2023 `(2, 14)` UTM (Code Golf Stack
  Exchange / esolangs.org), haskallcurry's 2026 `(2, 13)` UTM (GitHub), and
  Madison's 2026 unary `3x+1` machines (X). Checking esolangs.org, Code Golf /
  CSTheory Stack Exchange, bbchallenge wiki/forum, GitHub, and X catches work
  that never appears on arXiv or in TCS journals.
