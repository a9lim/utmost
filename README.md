# utmost — small Turing machine decidability & universality frontier

[![CI](https://github.com/a9lim/utmost/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/a9lim/utmost/actions/workflows/ci.yml)
[![crates.io](https://img.shields.io/crates/v/utmost.svg)](https://crates.io/crates/utmost)
[![license: AGPL-3.0-or-later](https://img.shields.io/badge/license-AGPL--3.0--or--later-blue.svg)](LICENSE)

Companion to [blam](https://github.com/a9lim/blam). `utmost` maps and compresses
the gap between **decidable** and **standard universal** single-tape
deterministic Turing machines (finite-support initial tape on a blank
background, explicit halting transition), with a zero-dependency Rust engine
and a standalone Lean 4 proof kernel (no Mathlib, no `sorry`). One cell,
`(13, 2)`, is verified by its author's own Lean + Mathlib proof in a separate
package ([`lean-upstream/`](lean-upstream/README.md)).

Writeup: [**Compressing the Small Turing Machine Frontier**](https://a9l.im/blog/small-turing-machine-frontier) ([PDF](https://a9l.im/small-turing-machine-frontier.pdf), source in [`writeups/`](writeups/frontier.tex)).

## Install

```bash
cargo install utmost    # the `utmost` CLI (zero external dependencies)
cargo add utmost        # the library engine
```

The Lean 4 formalizations (`lean/`, `lean-upstream/`), compressed certificate
stores (`decidability/data/`), research logs, and LaTeX writeup ship via git:

```bash
git clone https://github.com/a9lim/utmost
```

## Frontier table (`m ∈ [2, 14]` states × `n ∈ [2, 14]` symbols)

Everything outside this square is settled: `m = 1` (Hermann 1968) and `n = 1`
(trivial) are **decidable** (kernel-checked for all `n` and `m` in
`lean/Decidability/OneState.lean` and `OneSymbol.lean`); `m ≥ 15, n ≥ 2`
(dominated by `(13, 2)`) and `n ≥ 15, m ≥ 2` (dominated by `(2, 13)`) are
**standard universal**. **28 cells** remain open.

| m \ n | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|------:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
| **2** | D | D★ | c | c | c | C✓ | C | C | C | C | C | U✓ | U✓ |
| **3** | D | c | C✓ | C | C | C | U★ | U | U | U | U | U | U |
| **4** | ? | C✓ | C | U✓ | U | U | U | U | U | U | U | U | U |
| **5** | c | C | U★ | U | U | U | U | U | U | U | U | U | U |
| **6** | c | C | U | U | U | U | U | U | U | U | U | U | U |
| **7** | C✓ | C | U | U | U | U | U | U | U | U | U | U | U |
| **8** | C | U★ | U | U | U | U | U | U | U | U | U | U | U |
| **9** | C | U | U | U | U | U | U | U | U | U | U | U | U |
| **10** | C | U | U | U | U | U | U | U | U | U | U | U | U |
| **11** | C | U | U | U | U | U | U | U | U | U | U | U | U |
| **12** | C | U | U | U | U | U | U | U | U | U | U | U | U |
| **13** | U✓ | U | U | U | U | U | U | U | U | U | U | U | U |
| **14** | U✓ | U | U | U | U | U | U | U | U | U | U | U | U |

**Key.** A letter gives the cell's status, and a suffix where that status came
from. `D` propagates down-left and `U` and `C` up-right, by monotonicity.

- **Status:** `D` decidable; `U` standard universal; `C` open, holds a halting
  exact `3x+1` simulator; `c` open, holds a Collatz-like simulator on general
  inputs; `?` open, no Collatz-like machine known.
- **Suffix:** `★` settled first here; `✓` settled elsewhere since the frontier
  Neary & Woods left in 2009, and directly Lean-verified here; `?` claimed and
  not yet verified here (`D?`, `U?`). A bare letter marks a cell that has not
  moved since 2009 or that follows from a marked cell by monotonicity, so the
  marked cells are the frontier's motion since 2009.

The cells:

- `D★` — **Proved decidable for the first time here** (`lean/`): `(2, 3)` (`Decidability.M2N3.decidedBy`, settling Pavlotskaya's 1973 unpublished claim across 230,599 halting orbits: 139,471 by two structural families, 91,117 by closed set + rank, 11 individually proved; emitted table built via `lake build M2N3`, 71 MB, ~11.5 CPU-hours; see [`lean/README.md`](lean/README.md)).
- `D` — **Decidable, settled by 2009, and directly Lean-verified here**: `(2, 2)` (Pavlotskaya 1973; Kudlek 1996; `M2N2.lean`, 625 certificates) and `(3, 2)` (Pavlotskaya 1978; `M3N2.lean`, 153,929 orbits: 145,667 by 6 families, 8,262 by closed set + rank; `lake build M3N2`, 5.6 MB, ~2 CPU-hours), plus `(1, n)` and `(m, 1)` outside the square.
- `?` — **Open, no known Collatz-like machine**: `(4, 2)` (sole non-Collatz cell in the gap). Decided in Lean except for 282 listed tables (`Decidability.M4N2.ByCore.decidedBy_of_holes`: any decider right on those gives one right on the whole class), after a reduction from 55,958,553 halting orbits to a core of ≤ 85,809 orbits and an enumeration of all 9,991,252 irreducible tables ([`docs/STATUS.md`](docs/STATUS.md)).
- `c` — **Open, contains a Collatz-like simulator on general inputs**: minimal antichain `(5, 2)`, `(3, 3)`, `(2, 4)` (Michel 1993/2004/2014).
- `C✓` — **Halting exact `3x+1` simulator from elsewhere since 2009, proved and Lean-verified here** (`halts_iff_collatz` in `lean/Decidability/Collatz/`): Madison's (`@madis_sins`) four unary machines at **`(7, 2)`**, **`(4, 3)`**, **`(3, 4)`**, and **`(2, 7)`** (`M7N2.lean`, `M4N3.lean`, `M3N4.lean`, `M2N7.lean`; [`decidability/collatz-7x2.md`](decidability/collatz-7x2.md), [`decidability/collatz-unary.md`](decidability/collatz-unary.md)). These four form the active minimal halting `3x+1` antichain.
- `C` — **Open, contains a halting exact `3x+1` simulator** implied by `C✓` via monotonicity (covering every cell previously known to hold a never-halting `3x+1` machine).
- `U★` — **Standard universal, found and proved for the first time here** (`lean/Universality/`):
  - **`(3, 8)`** (`M3N8.lean`, [`universality/3x8.md`](universality/3x8.md)): 22 instructions + halt; spaced Grill Tag with power-of-two program weight over a prefix-XOR register.
  - **`(8, 3)`** (`M8N3.lean`, [`universality/8x3.md`](universality/8x3.md)): 23 instructions + halt; reversed-register Grill Tag with inverted queue bits.
  - **`(5, 4)`** (`M5N4.lean` and [`lean-upstream/`](lean-upstream/README.md) `Upstream/M5N4.lean`, [`universality/5x4-architectures.md`](universality/5x4-architectures.md)): 19 instructions + halt; haskallcurry's parity queue, fused (each append with the delete after it), on an integrate-then-difference register: going left the machine writes running parities, coming back it differences them, and each round trip rotates the program by one. `Utmost.M5N4.halts_iff` (in `lean/`, no Mathlib) proves it runs the fused queue; `Upstream.M5N4.uniformWitness` joins it to haskallcurry's `(13, 2)` theorem (noncomputable as `(13, 2)`'s is); `Upstream.M5N4.words_complete`: its halting set on words is RE and RE-complete under primitive recursive reductions, as for `(13, 2)`.
- `U✓` — **Standard universal, found elsewhere since 2009, directly Lean-verified here**:
  - Active antichain members:
    - **`(13, 2)`** ([haskallcurry/UTMs](https://github.com/haskallcurry/UTMs), 25 instructions + halt): parity-based bit queue, verified by its author's Lean + Mathlib proof built in [`lean-upstream/`](lean-upstream/README.md) (`Upstream.M13N2.uniformWitness` noncomputable; `Upstream.M13N2.words_complete` RE-complete via primitive recursive reductions; [`universality/13x2.md`](universality/13x2.md)).
    - **`(4, 5)`** ([haskallcurry/UTMs](https://github.com/haskallcurry/UTMs), 19 instructions + halt; smallest table on the universal antichain at 20 entries): gated bit queue via `WordQueueWitness`, proved in `lean/Universality/M4N5.lean` without Mathlib ([`universality/4x5-machine.md`](universality/4x5-machine.md)).
    - **`(2, 13)`** ([haskallcurry/UTMs](https://github.com/haskallcurry/UTMs), 25 instructions + halt): Grill Tag using blank as a register symbol, proved in `lean/Universality/M2N13.lean` without Mathlib ([`universality/2x13.md`](universality/2x13.md)).
  - Dominated: `(14, 2)` (haskallcurry 2026, `M14N2.lean`) and `(2, 14)` (ais523 2023, `M2N14.lean`).
- `U` — **Standard universal, implied by a `U★` or `U✓` cell** via monotonicity, or settled by 2009. Two of the latter are directly Lean-verified here as well: `(3, 9)` (Kudlek & Rogozhin 2002, `M3N9.lean`) and `(5, 5)` (Neary & Woods 2009, `M5N5.lean`); so is `(2, 17)`, found here (`M2N17.lean`, outside `[2, 14]²`).
- `D?`, `U?` — **Claimed, not yet verified here** (a rumor, or a published proof not yet checked): none at present. `(2, 14)` carried `U?` from ais523's 2023 claim until its Lean proof, and `(2, 3)` was in effect a `D?` on Pavlotskaya's unpublished 1973 claim.

Active minimal standard universal antichain: **`(13, 2)`, `(8, 3)`, `(5, 4)`, `(4, 5)`, `(3, 8)`, `(2, 13)`**. Every universal cell in the square is now Lean-verified or implied by one; Neary & Woods's `(6, 4)` (2009, bi-tag), until now the one literature-only cell (with `(7, 4)` above it), lies above `(5, 4)`.

## Repository map

- [`AGENTS.md`](AGENTS.md) — Repo orientation: canonical TM semantics, verification and build setup, codebase structure, and practical notes.
- [`docs/STATUS.md`](docs/STATUS.md) — Authoritative summary of active antichains, verified proof boundaries, and open docket.
- [`decidability/`](decidability/README.md) — Bottom-up work expanding the decidable staircase (`(2, 3)` and `(3, 2)` proved; `(4, 2)` active) and the `3x+1` machines of the gap.
- [`universality/`](universality/README.md) — Top-down work shrinking the standard UTM staircase (`(13, 2)`, `(8, 3)`, `(5, 4)`, `(4, 5)`, `(3, 8)`, `(2, 13)`).
- [`lean/`](lean/README.md) — Standalone Lean 4 kernel formalization (`Utmost`, `Decidability`, `Universality`).
- [`lean-upstream/`](lean-upstream/README.md) — Separate Lean 4 + Mathlib package building `haskallcurry/UTMs` and joining its `(13, 2)` theorem to `Utmost.TM 13 2`.
- [`writeups/`](writeups/frontier.tex) — LaTeX writeup and compiled PDF covering the `(3, 8)`, `(8, 3)`, `(2, 14)`, and `(2, 3)` results (with a note pointing to the live frontier).
- [`src/`](src/) — Zero-dependency Rust simulator, bbchallenge-format parser, differential-tested reference spec, symmetry-reduced enumerator, arbitrary-input survey, closed-regular-set and rank certificate search, and Lean literal emitter (`utmost`).

## Quick start

```bash
# Print the frontier table or run a standard-format TM on a blank or finite tape
utmost table
utmost run 1RB1LB_1LA0LC_1RZ1LD_1RD0RA --max-steps 1000
utmost lean 1RB1LB_1LA0LC_1RZ1LD_1RD0RA --name bb4

# Count a class up to symmetry, and survey it on every small start configuration
utmost enum 2 3
utmost survey 2 3 --max-span 6 --max-steps 4000

# Find a closed regular set showing a machine never halts, as a Lean certificate
utmost closed 1LB---_1RC0LB_1RB1RA --depth 0 --start "A:[0]" --lean parityBouncer

# Decide one machine on every finite tape: a closed set plus a rank outside it, as a Lean theorem
utmost rank 1LA0RA1LB_2RA0RB--- --lean slow1

# From a git clone: run the Rust test suite and kernel-check the Lean 4 proofs
cargo test --release
cd lean && lake build
```

## License

Licensed under [GNU AGPL-3.0-or-later](LICENSE).
