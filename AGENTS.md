# Working in `utmost`

Companion to [`blam`](https://github.com/a9lim/blam), exploring the frontier
between **decidable** and **standard universal** single-tape deterministic
Turing machines from both directions.

- [`README.md`](README.md) holds the public overview and live `[2, 14]²`
  frontier table.
- [`docs/STATUS.md`](docs/STATUS.md) tracks the active antichains, verified
  proofs, provenance, and open docket.
- [`decidability/README.md`](decidability/README.md),
  [`universality/README.md`](universality/README.md),
  [`lean/README.md`](lean/README.md), and
  [`lean-upstream/README.md`](lean-upstream/README.md) describe each side of
  the project and both Lean packages.
- [`writeups/frontier.tex`](writeups/frontier.tex) is the LaTeX writeup
  (published at <https://a9l.im/blog/small-turing-machine-frontier>).

## The Turing machine model

Rust (`src/`) and Lean (`lean/Utmost/TM.lean`, `lean/Utmost/Halting.lean`)
share one exact definition of a single-tape deterministic machine `TM m n`:

- **States:** `0 .. m - 1` (`A`, `B`, … in standard text format; `0` = `A`
  is the default start state unless a theorem quantifies over all states).
- **Symbols:** `0 .. n - 1`, where `0` is the blank symbol.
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

Standalone Lean 4 (`lean/lean-toolchain`, `v4.32.2`), with no Mathlib
dependency and zero `sorry`.

- **Default build:** `cd lean && lake build` checks `Utmost`, `Decidability`,
  and `Universality` (208 jobs, ~8–9 CPU-minutes from scratch on Linux).
- **Axioms and computability:** Executable deciders (`DecidedBy`) and UTM
  encoders (`UniformUTMWitness`, `StandardUTMWitness`) are computable
  (`propext` and `Quot.sound` only); proofs occasionally use
  `Classical.choice`. `#print axioms` is the standard sanity check.
- **Emitted class tables (`M2N3`, `M3N2`, `M3N2Core`):** The decidability
  proofs of `(2, 3)` and `(3, 2)` are large emitted certificate tables (71 MB /
  11.5 CPU-hours and 5.6 MB / 2 CPU-hours), generated deterministically from
  `decidability/data/*.txt.gz` rather than committed or included in the
  default `lake build`. [`lean/README.md`](lean/README.md) has the exact
  emission and Lake commands (`lake build M2N3`, `lake build M3N2`,
  `lake build M3N2Core`).
- **`(4, 2)`:**
  - The class theorem's chunks (`lake build M4N2Core M4N2Holes`, about 101
    CPU-hours, 75 GB of oleans) exist only on jobe.
  - New proofs of holes land as emitted batches. Each has a root
    `lean/<Name>Batch.lean`, a `lean_lib` in `lean/lakefile.toml`, its
    generated parts under the gitignored `lean/Generated/<Name>/`, and its
    machines in `decidability/data/4x2-<name>-proved.tsv`.
  - A batch is checked on the Mac by `lake build <Name>Batch`, under
    `lockf -k .git/heavy-build.lock` while other builds run. Later it is
    folded into the chunks on jobe (§7 of
    `decidability/targets/4x2-enumeration.md`).
  - `decidability/data/4x2-holes-left.tsv` lists the holes no batch takes
    yet.

### Lean 4 with Mathlib (`lean-upstream/`)

A separate Lake package (Lean `v4.37.0`, Mathlib `v4.37.0`) for upstream
Lean proofs used as published rather than carried over. Currently it pins
`haskallcurry/UTMs` at one commit, builds it, and joins its `(13, 2)` theorem
to `Utmost.TM 13 2` (`Upstream/Join.lean`, `Upstream/M13N2.lean`), and joins
our `(5, 4)` machine's simulation of the same parity queue, proved in
`lean/Universality/M5N4.lean`, to that theorem (`Upstream/M5N4.lean`; see
[`lean-upstream/README.md`](lean-upstream/README.md)).

- **Build:** `cd lean-upstream && lake exe cache get && lake build` (2,699
  jobs; about a minute on an M5 Max once Mathlib's cache is downloaded;
  `.lake/` is 7.9 GB).
- **Decoupled from `lean/`:** `lean-upstream` compiles `Utmost/TM.lean`,
  `Halting.lean`, `Universality.lean`, `Simulation.lean`, `Sweep.lean`,
  `OptStep.lean` and `Universality/M5N4.lean` directly (`srcDir = "../lean"`)
  rather than taking `lean/` as a Lake path dependency; making `lean/` a
  dependency would rebuild `lean/.lake/build` under `v4.37.0` and invalidate
  the 11.5 CPU-hour `M2N3` table.
- **Computability:** `Upstream.M13N2.uniformWitness` is `noncomputable` and
  uses `Classical.choice` because upstream chooses the simulated machine's
  layout from an existence proof; `Upstream.M13N2.words_complete` carries the
  computability claim (RE-completeness under Mathlib's primitive recursive
  reductions). `Upstream.M5N4.uniformWitness` is `noncomputable` for the same
  reason, and `Upstream.M5N4.words_complete` carries its computability;
  `Upstream/Halting.lean` gives RE membership of halting for any
  `Utmost.TM`. Since a module of `lean/` is compiled
  under both toolchains, `Universality/M5N4.lean` and the `Utmost` modules
  it imports need to build under `v4.32.2` and `v4.37.0` alike.

### Rust (`src/`)

The Rust crate (`utmost` on crates.io) has zero external dependencies and
packs only `src/`, `Cargo.toml`, `README.md`, and `LICENSE`.

- `cargo test --release` runs 109 tests including differential testing of the
  fast simulator (`machine.rs`) against the naive spec (`reference.rs`),
  symmetry enumeration, certificate search/checkers, and benchmark UTMs. One
  test checks `utmost table` (`frontier_mark` in `src/main.rs`) cell-for-cell
  against the `[2, 14]²` table in `README.md`, so table-mark updates live in
  both places.
- Every simulator in `src/` is fuel-bounded and returns a typed outcome rather
  than hanging.
- GitHub Actions CI (`.github/workflows/ci.yml`, Rust-only) checks
  `cargo fmt --all --check`, `cargo clippy --all-targets -- -D warnings`,
  `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps`, `cargo package --list`,
  and `cargo test --release`.
- `utmost lean <spec>` emits Lean transition-table literals directly from
  standard-format strings; pinning the standard string in a doc comment beside
  the Lean `def` makes tables easy to cross-check and prevents transcription
  typos.

### Frontier table marks (`README.md`)

In the `[2, 14]²` table a letter gives the status (`D` decidable, `U`
standard universal, `C` open with a halting `3x+1` machine, `c` open with a
Collatz-like machine, `?` open otherwise) and a suffix where it came from: `★`
settled first here, `✓` settled elsewhere since Neary & Woods's 2009 frontier
and Lean-verified here (for `(13, 2)` via its author's proof in
`lean-upstream/`), `?` claimed and not yet verified (`D?`, `U?`, for rumors;
none at present). A bare letter is a cell that hasn't moved since 2009 or
follows by monotonicity, so the suffixed cells are the frontier's motion since
2009; `(2, 2)`, `(3, 2)`, `(3, 9)` and `(5, 5)` are Lean-verified but bare for
that reason. A ★ claims priority, so a result found here that someone else had
first takes `✓` (as Madison's `3x+1` machines did).

Three more letters are reserved for cells that settle one of the two questions
without the other, or both the other way. None is in use yet, so
`frontier_mark` and the README legend gain them when the first cell takes one.
A cell's status is a pair, decidable or not and universal or not, and
decidability rules out universality, so six pairs can occur:

| | universal | not universal | unknown |
|---|---|---|---|
| **decidable** | impossible | `D` | impossible |
| **undecidable** | `U` | `I` | `u` |
| **unknown** | impossible | `d` | `?` (`c`, `C` as evidence) |

- `u`: a machine proved undecidable, no standard universal machine known.
- `d`: proved to hold no universal machine, decidability open.
- `I` (intermediate): an undecidable machine, and no universal machine in
  the cell.

Capitals settle both questions and lowercase settles one. "Universal" is the
`U` of `lean/Utmost/Universality.lean`, an encoding of every 2-symbol machine
that preserves halting, which is close to many-one completeness. So an `I`
cell can arise in two ways:
- its halting problem has a Turing degree strictly between decidable and
  complete;
- it is complete under Turing reductions but has no such encoding, as a
  Turing-complete simple set would be.

The first would be a natural solution to Post's problem, which has none since
Friedberg and Muchnik's priority constructions. The note on an `I` cell says
which of the two it is.

By monotonicity `u` and `U` carry upward and `d` and `D` carry downward. Above
an `I` a cell is at least `u`, and below it at least `d`. A `u` at `(4, 2)`
would turn `(5, 2)` and `(4, 3)` to bare `u`, with Michel's and Madison's
machines kept in the prose.

## Codebase structure and coupling

- `lean/Utmost/TM.lean` and `lean/Utmost/Halting.lean` sit underneath every
  downstream proof; editing their core definitions invalidates the whole
  build. Shared intermediate models (`TwoTag`, `BiTag`, `GeneraTag`,
  `GrillTag`, `GrillTagSpaced`, `NearyWoods`, `WordQueue`, `BitQueue`) and
  decidability families live as standalone additive modules under
  `lean/Utmost/`.
- Per-cell proofs live in their own modules under `lean/Decidability/` (and
  `lean/Decidability/Collatz/`) or `lean/Universality/`, imported by
  `lean/Decidability.lean` or `lean/Universality.lean`.
- Exploratory notes, dead ends, proof plans, and scratch scripts live under
  `decidability/` and `universality/`, keeping the repo root uncluttered.

## Practical notes

- **Short probes over blind searches:** Hand inspection of hard machines has
  consistently unlocked better proof architectures than multi-hour surveys
  (for example, inspecting six exponential-time `(2, 3)` machines revealed
  non-regular halting sets and led directly to the attractor +
  weighted-automaton rank design). Short probes—a trace, a count, one
  certificate, a few seconds to a few minutes—give higher signal per minute.
- **Persist partial findings to disk:** Appending intermediate findings and
  dead ends to a notes file under `decidability/` or `universality/` as work
  proceeds survives interrupted subagents, crashes, and context limits.
- **Where small-TM prior art lives:** Many small universal and `3x+1`
  machines appear first on esolangs.org, Code Golf / CSTheory Stack Exchange,
  the bbchallenge wiki/forum, GitHub, and X rather than arXiv or TCS journals
  (as with ais523's `(2, 14)`, haskallcurry's `(2, 13)`/`(4, 5)`/`(13, 2)`,
  and Madison's unary `3x+1` machines).
