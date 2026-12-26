# utmost — small Turing machine decidability & universality frontier

Companion to [blam](https://github.com/a9lim/blam). `utmost` maps and compresses
the gap between **decidable** and **standard universal** single-tape
deterministic Turing machines (finite input on a blank tape, explicit halting
transition), with a fast zero-dependency Rust simulator/emitter and a
standalone Lean 4 proof kernel (no Mathlib, no `sorry`).

## Frontier table (`m ∈ [2, 14]` states × `n ∈ [2, 17]` symbols)

Everything outside this rectangle is already settled: `m = 1` (Hermann 1968)
and `n = 1` (trivial) are **decidable**; `m ≥ 15, n ≥ 2` (Neary & Woods 2009)
and `n ≥ 18, m ≥ 2` (Rogozhin 1996) are **standard universal**. The two
decidable families are kernel-checked here for every `n` and every `m`
(`lean/Decidability/OneState.lean`, `lean/Decidability/OneSymbol.lean`).

| m \ n | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|------:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
| **2** | D★ | D★ | c | c | c | c | C | C | C | C | C | C | U★ | U | U | U★ |
| **3** | D★ | c | C | C | C | C | U★ | U★ | U | U | U | U | U | U | U | U |
| **4** | ? | c | C | C | U | U | U | U | U | U | U | U | U | U | U | U |
| **5** | c | C | C! | U★ | U | U | U | U | U | U | U | U | U | U | U | U |
| **6** | c | C! | U | U | U | U | U | U | U | U | U | U | U | U | U | U |
| **7** | c | C! | U | U | U | U | U | U | U | U | U | U | U | U | U | U |
| **8** | c | U★ | U | U | U | U | U | U | U | U | U | U | U | U | U | U |
| **9** | c | U | U | U | U | U | U | U | U | U | U | U | U | U | U | U |
| **10** | C | U | U | U | U | U | U | U | U | U | U | U | U | U | U | U |
| **11** | C | U | U | U | U | U | U | U | U | U | U | U | U | U | U | U |
| **12** | C | U | U | U | U | U | U | U | U | U | U | U | U | U | U | U |
| **13** | C! | U | U | U | U | U | U | U | U | U | U | U | U | U | U | U |
| **14** | C! | U | U | U | U | U | U | U | U | U | U | U | U | U | U | U |

**Key** (monotonicity: `U` propagates up-right; `D` propagates down-left):

- `D` — Decidable halting problem over all finite inputs, by a published proof: `(2,2)` (Pavlotskaya 1973; Kudlek 1996), `(3,2)` (Pavlotskaya 1978), plus `m=1` and `n=1`. Both cells of the rectangle are `D★` now.
- `D?` — Claimed decidable without published proof: `(2,3)` with a halting transition (Pavlotskaya 1973). No cell carries this mark since 2026-12-25, when `(2,3)` was proved here.
- `?` — Open, **no known Collatz-like machine**: `(4,2)` (the lone non-Collatz cell in the gap). A Lean theorem (`Decidability.M4N2.decidedBy_of_core`) reduces it to a core of at most 85,809 of its 55,958,553 orbits, the machines eighteen proved families leave; most of those have a certificate found automatically, and a few hundred by estimate need proofs of their own ([`docs/STATUS.md`](docs/STATUS.md), decidability item 3).
- `c` — Open, contains a Collatz-like simulator on general inputs: minimal antichain `(5,2)`, `(3,3)`, `(2,4)` (Michel 1993/2004/2014).
- `C` — Open, contains a never-halting exact `3x+1` simulator: minimal antichain `(10,2)`, `(5,3)`, `(3,4)`, `(2,8)` (Baiocchi; Margenstern; Michel 2014).
- `C!` — Open, contains an exact `3x+1` simulator that halts on the `2 ↔ 1` loop: minimal antichain `(13,2)`, `(6,3)`, `(5,4)` strictly inside the gap (Michel 2014).
- `U` — Standard Universal Turing Machine (finite input on blank tape): minimal antichain `(15,2)`, `(6,4)`, `(5,5)` (Neary & Woods 2009), `(4,6)` (Rogozhin 1996), `(8,3)` and `(3,8)` (this repository, 2026-12-25, on ais523's architecture; see `U★`), `(2,14)` (ais523 2023; proved here 2026-12-25, see `U★`). Above them and no longer minimal: `(9,3)` (Neary & Woods 2009) above `(8,3)`, `(3,9)` (Kudlek & Rogozhin 2002) above `(3,8)`, and `(2,17)` (this repository, 2026-12-25) and `(2,18)` (Rogozhin 1996) above `(2,14)`.
- `U?` — Claimed standard universal, by an argument that is neither refereed nor kernel-checked. No cell carries this mark since 2026-12-25: `(2,14)` had it for a few hours, until its proof below.
- `U★` — Standard universal, with the proof kernel-checked in `lean/` in this repository: `(3,9)`, Kudlek & Rogozhin's machine (`lean/Universality/M3N9.lean`, `Utmost.M3N9.witness : StandardUTMWitness M3N9.machine`), and `(5,5)`, Neary & Woods's machine (`lean/Universality/M5N5.lean`, `Utmost.M5N5.uniformWitness : UniformUTMWitness M5N5.machine`). And `(2,17)`, a machine found here: Rogozhin's `(2,18)` machine with one symbol and two instructions removed, made to work by a different encoding of the tag system (`lean/Universality/M2N17.lean`, `Utmost.M2N17.uniformWitness : UniformUTMWitness M2N17.machine`; the design is in `universality/2x17.md`). Its proof has been checked by the Lean kernel and by nobody else. And `(2,14)`, **ais523's machine of 2023** (a [Code Golf Stack Exchange answer](https://codegolf.stackexchange.com/a/265539) and the [esolangs wiki](https://esolangs.org/wiki/Grill_Tag)), which this repository did not find and whose existence its literature search missed: `lean/Universality/M2N14.lean`, `Utmost.M2N14.uniformWitness : UniformUTMWitness M2N14.machine` (2026-12-25). The machine simulates Grill Tag, a cyclic tag system whose appendants are `0`, `010`, `01010`, …; the machine, the system, and the argument that the system is universal are ais523's, and the Lean proof follows them link by link ([`universality/2x14.md`](universality/2x14.md)). As far as we know it had no refereed or formal proof before; this one has been checked by the Lean kernel and by nobody else. And `(3,8)`, **a machine found here on 2026-12-25**, the first with three states below nine symbols: `lean/Universality/M3N8.lean`, `Utmost.M3N8.uniformWitness : UniformUTMWitness M3N8.machine`. It keeps ais523's program register and simulates Grill Tag only as far as universality needs: on words in which every `1` is followed by a `0`, where it keeps one cell for the pair, and on programs whose size is a power of two, which the translation from Turing machines supplies by lengthening a run that is never used. That removes the inversion and the padding of the `(2,14)` ([`universality/3x8.md`](universality/3x8.md)). Its proof has been checked by the Lean kernel and by nobody else. And `(8,3)`, **a second machine found here the same day**, the first with three symbols below nine states: `lean/Universality/M8N3.lean`, `Utmost.M8N3.uniformWitness : UniformUTMWitness M8N3.machine`. It has the same register, swept away from the word so that the cells already read lie where they change nothing, and Grill Tag's own queue with its bits inverted; it needs the programs whose size is a power of two and no restriction on words ([`universality/8x3.md`](universality/8x3.md)). Its proof has been checked by the Lean kernel and by nobody else. The mark is on the cell whose machine is proved; it is not propagated.
- `D★` — Decidable, with the proof kernel-checked in `lean/` in this repository: `(2,2)` (`lean/Decidability/M2N2.lean`, `Decidability.M2N2.decidedBy : DecidedBy Decidability.M2N2.decide`). The result is Pavlotskaya's; the proof here is a table, one closed set and one rank for each of the 625 machines that matter, checked by the kernel and assembled by `lean/Utmost/Cell.lean`. `(2,3)` (`lean/Decidability/M2N3.lean`, `Decidability.M2N3.decidedBy : DecidedBy Decidability.M2N3.decide`, 2026-12-25): of the 230,599 symmetry orbits with a halting instruction, 139,471 pass by two structural families, 91,117 by a closed set and a rank each, and 11 by a theorem of their own. No proof of this cell had been published; this one has been checked by the Lean kernel and by nobody else. `(3,2)` (`lean/Decidability/M3N2.lean`, `Decidability.M3N2.decidedBy : DecidedBy Decidability.M3N2.decide`, 2026-12-25; the result is Pavlotskaya's): 153,929 orbits, 145,667 by six families and 8,262 by a closed set and a rank. The tables of these two classes are emitted, not committed (71 MB and 5.6 MB of Lean), and they are built by the Lake targets `M2N3` and `M3N2`, not by the default `lake build`; [`lean/README.md`](lean/README.md) has the commands, which take about 11.5 and 2 CPU-hours of kernel time.

## Repository map

- [`AGENTS.md`](AGENTS.md) — Ground rules, canonical TM semantics, verification bar, and multi-agent workflow.
- [`docs/STATUS.md`](docs/STATUS.md) — Single authority for active antichains, verified proof boundaries, and ordered docket.
- [`decidability/`](decidability/README.md) — Bottom-up work expanding the decidable staircase (`(2,3)` and `(3,2)` done; `(4,2)` next).
- [`universality/`](universality/README.md) — Top-down work shrinking the standard UTM staircase (`(2,14)`, `(15,2)`, `(3,8)`, `(4,6)`, `(5,5)`, `(6,4)`, `(8,3)`).
- [`lean/`](lean/README.md) — Standalone Lean 4 kernel formalization (`Utmost`, `Decidability`, `Universality`).
- [`src/`](src/) — Fast, zero-dependency Rust simulator, bbchallenge-format parser, differential-tested reference spec, symmetry-reduced class enumerator, arbitrary-input survey, closed-regular-set and rank certificate search, and Lean literal emitter (`utmost`).

## Quick start

```bash
# Build and test the Rust engine (reference spec vs fast machine + benchmark TMs)
cargo test --release

# Print the frontier table or run a standard-format TM on a blank or finite tape
cargo run --release -- table
cargo run --release -- run 1RB1LB_1LA0LC_1RZ1LD_1RD0RA --max-steps 1000
cargo run --release -- lean 1RB1LB_1LA0LC_1RZ1LD_1RD0RA --name bb4

# Count a class up to symmetry, and survey it on every small start configuration
cargo run --release -- enum 2 3
cargo run --release -- survey 2 3 --max-span 6 --max-steps 4000

# Find a closed regular set showing a machine never halts, as a Lean certificate
cargo run --release -- closed 1LB---_1RC0LB_1RB1RA --depth 0 --start "A:[0]" --lean parityBouncer

# Decide one machine on every finite tape: a closed set plus a rank outside it, as a Lean theorem
cargo run --release -- rank 1LA0RA1LB_2RA0RB--- --lean slow1

# Kernel-check the Lean 4 foundation and all proved frontier modules
cd lean && lake build
```

## License

Licensed under [GNU AGPL-3.0-or-later](LICENSE).
