# utmost — small Turing machine decidability & universality frontier

[![CI](https://github.com/a9lim/utmost/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/a9lim/utmost/actions/workflows/ci.yml)
[![crates.io](https://img.shields.io/crates/v/utmost.svg)](https://crates.io/crates/utmost)
[![license: AGPL-3.0-or-later](https://img.shields.io/badge/license-AGPL--3.0--or--later-blue.svg)](LICENSE)

Companion to [blam](https://github.com/a9lim/blam). `utmost` maps and compresses
the gap between **decidable** and **standard universal** single-tape
deterministic Turing machines (finite-support initial tape on a blank
background, explicit halting transition), with a zero-dependency Rust engine
and a standalone Lean 4 proof kernel (no Mathlib, no `sorry`). The proofs of
`(13, 2)`, `(12, 2)`, `(11, 2)`, `(5, 4)`, `(7, 3)` and `(3, 7)` also use the Lean + Mathlib package
[`lean-upstream/`](lean-upstream/README.md).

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
(dominated by `(11, 2)`) and `n ≥ 15, m ≥ 2` (dominated by `(2, 13)`) are
**standard universal**. **24 cells** remain open.

| m \ n | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|------:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
| **2** | D | D★ | c | c | c | C✓ | C | C | C | C | C | U✓ | U✓ |
| **3** | D | c | C✓ | C | C | U★ | U★ | U | U | U | U | U | U |
| **4** | ? | C✓ | C | U✓ | U | U | U | U | U | U | U | U | U |
| **5** | c | C | U★ | U | U | U | U | U | U | U | U | U | U |
| **6** | c | C | U | U | U | U | U | U | U | U | U | U | U |
| **7** | C✓ | U★ | U | U | U | U | U | U | U | U | U | U | U |
| **8** | C | U★ | U | U | U | U | U | U | U | U | U | U | U |
| **9** | C | U | U | U | U | U | U | U | U | U | U | U | U |
| **10** | C | U | U | U | U | U | U | U | U | U | U | U | U |
| **11** | U★ | U | U | U | U | U | U | U | U | U | U | U | U |
| **12** | U★ | U | U | U | U | U | U | U | U | U | U | U | U |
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

The marked cells:

- `D★` **`(2, 3)`**, proved decidable here for the first time
  (`Decidability.M2N3.decidedBy`). It settles Pavlotskaya's unpublished 1973
  claim across 230,599 halting orbits; the emitted table is built by `lake
  build M2N3` (71 MB, about 11.5 CPU-hours; see [`lean/README.md`](lean/README.md)).
- `D` **`(2, 2)`** (Pavlotskaya 1973, Kudlek 1996) and **`(3, 2)`**
  (Pavlotskaya 1978), re-proved in Lean (`M2N2.lean`, `lake build M3N2`).
- `?` **`(4, 2)`**, the one open cell with no Collatz-like machine known.
  `Decidability.M4N2.ByCore.decidedBy_of_holes` decides it in Lean except on
  23 listed tables, of which 21 remain open ([`docs/STATUS.md`](docs/STATUS.md)).
- `c` **`(5, 2)`, `(3, 3)`, `(2, 4)`**: the Collatz-like antichain (Michel
  1993/2004/2014).
- `C✓` **`(7, 2)`, `(4, 3)`, `(3, 4)`, `(2, 7)`**: Madison's (`@madis_sins`)
  unary halting `3x+1` machines, proved here (`halts_iff_collatz` in
  `lean/Decidability/Collatz/`; [`collatz-7x2.md`](decidability/collatz-7x2.md),
  [`collatz-unary.md`](decidability/collatz-unary.md)).
- `U★`, found and proved here
  - **`(11, 2)`**, 21 moves and one halt. On an empty queue, deletes
    keep the program moving until the next sample halts. This saves the
    lookahead state of the twelve-state machine
    ([`11x2.md`](universality/11x2.md)).
  - **`(12, 2)`**, 23 moves and one halt. A binary register grows at
    both ends, and a queue sample always falls between two ones. The
    compiler uses the same packet layout as the seven-state machine
    ([`12x2-utm.md`](universality/12x2-utm.md)).
  - **`(8, 3)`**, 23 instructions + halt: reversed-register Grill Tag
    ([`8x3.md`](universality/8x3.md)).
  - **`(7, 3)`**, 20 instructions + halt. A moving separator lets the
    register and data share a parity scan. A fixed register suffices for
    RE-complete halting when only the data vary
    ([`7x3.md`](universality/7x3.md)).
  - **`(5, 4)`**, 19 instructions + halt: haskallcurry's parity queue, fused,
    on an integrate-then-difference register. `Utmost.M5N4.halts_iff` is in
    `lean/`, and [`lean-upstream/`](lean-upstream/README.md) joins it to the
    `(13, 2)` theorem ([`5x4-architectures.md`](universality/5x4-architectures.md)).
  - **`(3, 7)`**, 18 move instructions and three halting entries.
    The tape records the sweep direction, so the same two states can
    integrate and take differences. This implements the `(7, 3)` queue
    ([`3x7.md`](universality/3x7.md)).
  - **`(3, 8)`**, 22 instructions + halt: spaced Grill Tag
    ([`3x8.md`](universality/3x8.md)).
- `U✓`, found elsewhere since 2009 and Lean-verified here:
  - **`(13, 2)`** ([haskallcurry/UTMs](https://github.com/haskallcurry/UTMs)),
    25 instructions + halt: a parity bit queue, checked by its author's Lean +
    Mathlib proof in [`lean-upstream/`](lean-upstream/README.md)
    ([`13x2.md`](universality/13x2.md)).
  - **`(4, 5)`** (haskallcurry), 19 instructions + halt: a gated bit queue,
    tied with `(5, 4)` for fewest entries on the antichain ([`4x5-machine.md`](universality/4x5-machine.md)).
  - **`(2, 13)`** (haskallcurry), 25 instructions + halt: Grill Tag with blank
    as a register symbol ([`2x13.md`](universality/2x13.md)).
  - Dominated: `(14, 2)` (haskallcurry 2026) and `(2, 14)` (ais523 2023).
- `U` is settled by 2009 or implied by a marked cell. `(3, 9)` (Kudlek &
  Rogozhin 2002) and `(5, 5)` (Neary & Woods 2009) are also verified here, as
  is `(2, 17)` outside the square, which was found here.

The universal antichain is **`(11, 2)`, `(7, 3)`, `(5, 4)`, `(4, 5)`,
`(3, 7)`, `(2, 13)`**, and every universal cell in the square is
Lean-verified or implied by one. One open hypothesis about Rule 110 on
finite rows, `R110.Universal eventD`, would also move `(6, 3)` and
`(3, 6)`. Lean-checked detectors there halt exactly on that event
([`docs/STATUS.md`](docs/STATUS.md)).

## Repository map

- [`AGENTS.md`](AGENTS.md) — Repo orientation: canonical TM semantics, verification and build setup, codebase structure, and practical notes.
- [`docs/STATUS.md`](docs/STATUS.md) — Authoritative summary of active antichains, verified proof boundaries, and open docket.
- [`decidability/`](decidability/README.md) — Bottom-up work expanding the decidable staircase (`(2, 3)` and `(3, 2)` proved; `(4, 2)` active) and the `3x+1` machines of the gap.
- [`universality/`](universality/README.md) — Top-down work shrinking the standard UTM staircase (`(11, 2)`, `(7, 3)`, `(5, 4)`, `(4, 5)`, `(3, 7)`, `(2, 13)`).
- [`lean/`](lean/README.md) — Standalone Lean 4 kernel formalization (`Utmost`, `Decidability`, `Universality`).
- [`lean-upstream/`](lean-upstream/README.md) — Lean 4 + Mathlib proofs for `(13, 2)`, `(12, 2)`, `(11, 2)`, `(5, 4)`, `(7, 3)` and `(3, 7)` using `haskallcurry/UTMs`.
- [`writeups/`](writeups/frontier.tex) — LaTeX writeup and compiled PDF covering the `(3, 8)`, `(8, 3)`, `(2, 14)`, and `(2, 3)` results (with a note pointing to the live frontier).
- [`src/`](src/) — Zero-dependency Rust simulator, bbchallenge-format parser, differential-tested reference spec, symmetry-reduced enumerator, arbitrary-input survey, closed-regular-set and rank certificate search, and Lean literal emitter (`utmost`).

## Quick start

```bash
# Print the frontier table or run a standard-format TM on a blank or finite tape
utmost table
utmost run 1RB1LB_1LA0LC_1RZ1LD_1RD0RA --max-steps 1000
utmost lean 1RB1LB_1LA0LC_1RZ1LD_1RD0RA --name bb4

# Exercise every entry of the (11, 2) machine in 1,729 steps
utmost diff 1RC1RB_0RF0RA_1RE1RD_1RB1RC_---0RG_0LJ0LJ_0RH1RG_0RI1RH_0RD1RG_0LK1LJ_0RA1LJ --tape 0101111111111111111111111111111100110101 --max-steps 1729

# Exercise every entry of the (7, 3) machine in 194 steps
utmost diff 1RC1RA1RB_2RD2RB2RA_1LF0RB0RB_1RC0LG0LG_---1LE2LF_0LG2LE1LF_0RA1LG2LG --tape 2112021 --max-steps 194

# Empty delete on the (3, 7) machine
utmost diff 4RB3RA4RB2LB1LA6RC5LA_2LC4RB3RA1LB2LA6RB5LA_---5LA5LA---1LA6RC--- --tape 05222252 --max-steps 97

# Count a class up to symmetry, and survey it on every small start configuration
utmost enum 2 3
utmost survey 2 3 --max-span 6 --max-steps 4000

# Find a closed regular set showing a machine never halts, as a Lean certificate
utmost closed 1LB---_1RC0LB_1RB1RA --depth 0 --start "A:[0]" --lean parityBouncer

# Decide one machine on every finite tape: a closed set plus a rank outside it, as a Lean theorem
utmost rank 1LA0RA1LB_2RA0RB--- --lean slow1

# From a git clone: run the Rust test suite and kernel-check the Lean 4 proofs
cargo test --release
(cd lean && lake build)
(cd lean-upstream && lake exe cache get && lake build)
```

## License

Licensed under [GNU AGPL-3.0-or-later](LICENSE).
