# utmost — small Turing machine decidability & universality frontier

[![CI](https://github.com/a9lim/utmost/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/a9lim/utmost/actions/workflows/ci.yml)
[![crates.io](https://img.shields.io/crates/v/utmost.svg)](https://crates.io/crates/utmost)
[![license: AGPL-3.0-or-later](https://img.shields.io/badge/license-AGPL--3.0--or--later-blue.svg)](LICENSE)

Companion to [blam](https://github.com/a9lim/blam). `utmost` maps and compresses
the gap between **decidable** and **standard universal** single-tape
deterministic Turing machines (finite-support initial tape on a blank
background, explicit halting transition), with a fast zero-dependency Rust
engine and a standalone Lean 4 proof kernel (no Mathlib, no `sorry`). One
cell, `(13, 2)`, is checked by its author's own Lean proof instead, built
here with Mathlib in a package of its own.

Writeup: [**Compressing the Small Turing Machine Frontier**](https://a9l.im/blog/small-turing-machine-frontier) ([PDF](https://a9l.im/small-turing-machine-frontier.pdf), source in [`writeups/`](writeups/frontier.tex)).

## Install

```bash
cargo install utmost    # the `utmost` CLI (zero external dependencies)
cargo add utmost        # the library engine
```

The Lean 4 formalization (`lean/`), compressed certificate stores
(`decidability/data/`), research logs, and LaTeX writeup ship via the git
repository:

```bash
git clone https://github.com/a9lim/utmost
```

## Frontier table (`m ∈ [2, 14]` states × `n ∈ [2, 14]` symbols)

Everything outside this square is already settled: `m = 1` (Hermann 1968)
and `n = 1` (trivial) are **decidable**; `m ≥ 15, n ≥ 2` (dominated by
`(14, 2)`, haskallcurry 2026, proved here, itself now above his `(13, 2)`;
also `(15, 2)`, Neary & Woods 2009)
and `n ≥ 15, m ≥ 2` (dominated by `(2, 13)`, haskallcurry 2026, and `(2, 14)`,
ais523 2023, both proved here; also
`(2, 17)` proved here and `(2, 18)`, Rogozhin 1996) are **standard universal**.
The two decidable families are kernel-checked here for every `n` and every `m`
(`lean/Decidability/OneState.lean`, `lean/Decidability/OneSymbol.lean`).

| m \ n | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|------:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
| **2** | D✓ | D★ | c | c | c | C✓ | C! | C! | C! | C! | C! | U✓ | U✓ |
| **3** | D✓ | c | C✓ | C! | C! | C! | U★ | U✓ | U· | U· | U· | U· | U· |
| **4** | ? | C✓ | C! | U✓ | U· | U· | U· | U· | U· | U· | U· | U· | U· |
| **5** | c | C! | C! | U✓ | U· | U· | U· | U· | U· | U· | U· | U· | U· |
| **6** | c | C! | U | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· |
| **7** | C✓ | C! | U | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· |
| **8** | C! | U★ | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· |
| **9** | C! | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· |
| **10** | C! | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· |
| **11** | C! | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· |
| **12** | C! | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· |
| **13** | U✓ | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· |
| **14** | U✓ | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· | U· |

**Key** (monotonicity: `U` propagates up-right; `D` propagates down-left):

- `D★` — **Proved decidable for the first time here** (kernel-checked in `lean/`): `(2,3)` (`lean/Decidability/M2N3.lean`, `Decidability.M2N3.decidedBy : DecidedBy Decidability.M2N3.decide`, 2026-12-25). Pavlotskaya (1973) claimed decidability for `(2,3)` with a halting transition without publishing a proof. Of the 230,599 symmetry orbits with a halting instruction, 139,471 pass by two structural families, 91,117 by a closed set and a rank each, and 11 by a theorem of their own; checked by the Lean kernel and read by nobody. (Emitted table: 71 MB of Lean, built via `lake build M2N3`, ~11.5 CPU-hours; see [`lean/README.md`](lean/README.md).)
- `D✓` — **Previously proved decidable, directly Lean-verified here**: `(2,2)` (Pavlotskaya 1973; Kudlek 1996; `lean/Decidability/M2N2.lean`, 625 certificates assembled by `lean/Utmost/Cell.lean`) and `(3,2)` (Pavlotskaya 1978; `lean/Decidability/M3N2.lean`, 153,929 orbits: 145,667 by six families and 8,262 by closed set and rank; 5.6 MB emitted, `lake build M3N2`, ~2 CPU-hours), plus the boundary families `(1,n)` (Hermann 1968) and `(m,1)` outside the square.
- `?` — Open, **no known Collatz-like machine**: `(4,2)` (the lone non-Collatz cell in the gap). A Lean theorem (`Decidability.M4N2.decidedBy_of_core`) reduces it to a core of at most 85,809 of its 55,958,553 orbits, the machines eighteen proved families leave; most of those have a certificate found automatically, and a few hundred by estimate need proofs of their own ([`docs/STATUS.md`](docs/STATUS.md), decidability item 3).
- `c` — Open, contains a Collatz-like simulator on general inputs: minimal antichain `(5,2)`, `(3,3)`, `(2,4)` (Michel 1993/2004/2014).
- `C✓` — **Halting exact `3x+1` simulator from elsewhere, proved and Lean-verified here** (`halts_iff_collatz` under `lean/Decidability/Collatz/`, 2026-12-26). All are Madison's (@madis_sins on X), each started in `A` on the first cell of a block of `n ≥ 1` ones, and each came with no encoding and no proof: `(7,2)` (`1LE0RB_1RF1RC_1LD0RC_0LE0RA_1LA1LB_0RZ1RG_1LC0RG`, posted 2026-12-17, reported there as found by Gemini with an SMT solver; `M7N2.lean`, [`decidability/collatz-7x2.md`](decidability/collatz-7x2.md)); `(4,3)` (`1LD0RB0RZ_2RC1RC0RB_2LA0RC1LC_1LA1LB1RB`, `M4N3.lean`), `(3,4)` (`0RA0RB1LB1RC_3RC2RC1LA---_1LC2RC0LA0RZ`, `M3N4.lean`) and `(2,7)` (`5RB2RB6LA4LB0RA0RZ---_1LA3RB0RA1LB1LA1RB5RB`, `M2N7.lean`), sent to a9 on 2026-12-26 ([`decidability/collatz-unary.md`](decidability/collatz-unary.md), where how each runs is worked out). They hold the number in unary, where Michel's are in binary: `(3,4)` as `n − 1` twos, `(4,3)` as `n − 2` blank cells, `(2,7)` as the `n` ones themselves. These four are the minimal halting `3x+1` antichain: `(7,2)`, `(4,3)`, `(3,4)`, `(2,7)` (replacing Michel 2014's `(13,2)`, `(6,3)`, `(5,4)`).
- `C!` — Open, contains an exact `3x+1` simulator that halts on the `2 ↔ 1` loop, propagated up-right from `C✓`. Every cell that held a never-halting exact `3x+1` machine (Baiocchi; Margenstern; Michel 2014: `(10,2)`, `(5,3)`, `(3,4)`, `(2,8)`) now carries one of these two marks, so the table has no mark `C` any more. Four machines above the antichain, at `(5,3)`, `(4,4)`, `(3,7)` and `(2,8)`, were found and proved here on 2026-12-26 before Madison's three were known here ([`decidability/collatz-small.md`](decidability/collatz-small.md): they write `n − 1` in binary or ternary); hers came first and are lower, so those cells carry no mark of their own.
- `U★` — **Standard universal, found and proved for the first time here** (kernel-checked in `lean/`):
  - `(3,8)` (2026-12-25, first with three states below nine symbols): `lean/Universality/M3N8.lean`, `Utmost.M3N8.uniformWitness : UniformUTMWitness M3N8.machine`. Recuts ais523's prefix-XOR Grill Tag register using spaced words (one cell for `10`) and power-of-two program weight (lengthening an unused run), removing word inversion and in-machine padding ([`universality/3x8.md`](universality/3x8.md)). Checked by the Lean kernel and read by nobody.
  - `(8,3)` (2026-12-25, first with three symbols below nine states): `lean/Universality/M8N3.lean`, `Utmost.M8N3.uniformWitness : UniformUTMWitness M8N3.machine`. Sweeps the prefix-XOR register away from the word so consumed cells sit as harmless zeros at the sweep start, and inverts Grill Tag's queue bits so one transition handles both the separator and the first cell of an appended pair; needs only power-of-two program weight on arbitrary words ([`universality/8x3.md`](universality/8x3.md)). Checked by the Lean kernel and read by nobody.
- `U✓` — **Previously known standard universal, directly Lean-verified here**:
  - `(4,5)` (**the machine of [haskallcurry/UTMs](https://github.com/haskallcurry/UTMs)**, 2026-12-27, first with four states below six symbols, and at 20 entries the smallest table on the universal antichain, where the least had been 24; published with its own proof in Lean and Mathlib): `0RC3LA4LA1LA2LA_2LA3RB4RB1RB2RC_---3RD4RD2RC1RB_1LA3RD4RD3RA3LA`, started in `A` on the blank left of its word; 19 instructions and the halt. `lean/Universality/M4N5.lean`, `Utmost.M4N5.uniformWitness` (2026-12-27). Its starting point is a table of this repository, `T45a'` of [`universality/grill/system-4x5.md`](universality/grill/system-4x5.md), whose queue system was left there with its universality open. Three entries are changed: the two appends write each other's digit, which makes the system the queue of bits of the `(14,2)` machine (a digit `1` is the bit `1`, a digit `2` the bits `0 1`, and the gate holds the bit a delete took), and the sweep over the register starts with carry one, which sends a delete on the empty queue to the halt. Proved here a second time, in this repository's definitions and without Mathlib, by carrying over the machine half of their proof and joining it to the word queue already here ([`universality/4x5-machine.md`](universality/4x5-machine.md)); their project was not built here. It lies below Rogozhin's `(4,6)` and Neary & Woods's `(5,5)`.
  - `(14,2)` (**the machine of [haskallcurry/UTMs](https://github.com/haskallcurry/UTMs)**, 2026-12-27, first with two symbols below fifteen states, now above his `(13,2)`; published with its own proof in Lean and Mathlib): `0RB1RA_0RG1RA_---1LH_1RE1RD_0RC0LC_0RG1RF_1LD1RF_0LI1LH_1LN1LH_0RA1RK_0RJ1RL_0RD1RM_1RL0RJ_0RJ1RE`, started in `H`. `lean/Universality/M14N2.lean`, `Utmost.M14N2.uniformWitness` (2026-12-27). It reads commands off a prefix-XOR register as the two-symbol machines of ais523 do, but the commands drive a queue of bits (append `1` or `0 1` as the front bit is `0` or `1`, or delete the front bit), and the reduction from Genera Tag goes through a queue of words and a queue of packets with a counter of eighteen positions. Proved here a second time, in this repository's definitions and without Mathlib, by carrying over the three layers of their proof below Genera Tag and joining them to the 2-tag chain already here ([`universality/14x2.md`](universality/14x2.md), section 7); their project was not built here.
  - `(13,2)` (**the machine of [haskallcurry/UTMs](https://github.com/haskallcurry/UTMs)**, 2026-12-27, first with two symbols below fourteen states; published with its own proof in Lean and Mathlib): `0RB1RA_0RE1RB_1RF1RC_0RJ0LC_1RH1RA_0RI0LG_0LH1LG_1LD1LG_---1LG_0RA1RK_0RJ1RL_0RC1RM_1RL0RJ`, started in `G` on the first bit of its word; 25 instructions and the halt. Its rows are the states they call `A B D F I J L M P U V W X`. A queue of bits in which a push adds `1 0 1` or `0 1 0 1` by the parity of the zeros in the queue, and a pop on the empty queue is the halt. **Verified by their proof as they published it, and not proved here a second time**: [`lean-upstream/`](lean-upstream/README.md) requires their repository at commit `07f5d3c`, builds it with Mathlib, and joins it to this repository's machine model, the table entry for entry and the run step for step (`lean-upstream/Upstream/M13N2.lean`, 2026-12-27). Two statements come out for `Utmost.TM 13 2`. `Upstream.M13N2.uniformWitness` has the type the other cells have and is `noncomputable`: their proof takes the layout of a simulated machine by `Classical.choice`, so its encoder cannot be run. `Upstream.M13N2.words_complete` says that the words on which the machine halts are recursively enumerable and that every recursively enumerable set reduces to them by a primitive recursive map. Their proof simulates binary machines directly, through packets of tokens and two stacks ([`universality/13x2.md`](universality/13x2.md)).
  - `(2,13)` (**the machine of [haskallcurry/UTMs](https://github.com/haskallcurry/UTMs)**, December 2026: ais523's `(2,14)` with one symbol saved, the blank doing the work of a register symbol; published with its own proof in Lean and Mathlib): `lean/Universality/M2N13.lean`, `Utmost.M2N13.uniformWitness` (2026-12-26). Proved here a second time, in this repository's definitions and without Mathlib, by carrying over the `(2,14)` proof ([`universality/2x13.md`](universality/2x13.md)); their project was not built here.
  - `(2,14)` (**ais523's machine of 2023**, [Code Golf Stack Exchange](https://codegolf.stackexchange.com/a/265539) and [esolangs wiki](https://esolangs.org/wiki/Grill_Tag), which our initial literature search missed): `lean/Universality/M2N14.lean`, `Utmost.M2N14.uniformWitness` (2026-12-25). Formalizes the full four-link chain to Grill Tag ([`universality/2x14.md`](universality/2x14.md)); as far as we know this is its first refereed or formal proof, checked by the Lean kernel and read by nobody. Now dominated by `(2,13)`.
  - `(3,9)` (Kudlek & Rogozhin 2002, now dominated by `(3,8)`): `lean/Universality/M3N9.lean`, `Utmost.M3N9.witness`.
  - `(5,5)` (Neary & Woods 2009, now dominated by `(4,5)`): `lean/Universality/M5N5.lean`, `Utmost.M5N5.uniformWitness`.
  - Outside `[2,14]²`: `(2,17)` (found and Lean-verified here in `lean/Universality/M2N17.lean`, Rogozhin's `(2,18)` minus one symbol; smallest known 2-state 2-tag UTM, now dominated by `(2,13)`).
- `U·` — **Standard universal, implied by a Lean-verified cell** (`U★` or `U✓` propagated up-right by monotonicity).
- `U` — **Standard universal by a proof published elsewhere only** (not yet Lean-verified here or dominated by a Lean-verified cell): `(6,4)` (Neary & Woods 2009), plus `(7,4)` above it. Rogozhin's `(4,6)` (1996) now lies above `(4,5)`, and Neary & Woods's `(15,2)` (2009), outside `[2,14]²`, above `(14,2)`. Active minimal universal antichain: `(13,2)`, `(8,3)`, `(6,4)`, `(4,5)`, `(3,8)`, `(2,13)`.

## Repository map

- [`AGENTS.md`](AGENTS.md) — Repo orientation: canonical TM semantics, verification and build setup, codebase structure, and notes from earlier sessions.
- [`docs/STATUS.md`](docs/STATUS.md) — Single authority for active antichains, verified proof boundaries, and ordered docket.
- [`decidability/`](decidability/README.md) — Bottom-up work expanding the decidable staircase (`(2,3)` and `(3,2)` done; `(4,2)` next), and the `3x+1` machines of the gap.
- [`universality/`](universality/README.md) — Top-down work shrinking the standard UTM staircase (`(2,13)`, `(13,2)`, `(3,8)`, `(4,5)`, `(6,4)`, `(8,3)`).
- [`lean/`](lean/README.md) — Standalone Lean 4 kernel formalization (`Utmost`, `Decidability`, `Universality`).
- [`lean-upstream/`](lean-upstream/README.md) — A second Lake package, with Mathlib: `haskallcurry/UTMs` at one commit, built as published, and its `(13,2)` theorem joined to the machine model of `lean/`.
- [`writeups/`](writeups/frontier.tex) — LaTeX paper and compiled PDF summarizing the `(3,8)`, `(8,3)`, `(2,14)`, and `(2,3)` results.
- [`src/`](src/) — Fast, zero-dependency Rust simulator, bbchallenge-format parser, differential-tested reference spec, symmetry-reduced class enumerator, arbitrary-input survey, closed-regular-set and rank certificate search, and Lean literal emitter (`utmost`).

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
