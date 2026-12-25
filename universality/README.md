# Standard Universality Frontier (Upper Staircase)

Goal: push the **standard universal** boundary down-left by constructing
strictly smaller single-tape deterministic UTMs (finite input on a blank tape,
explicit `.halt` transition) and proving universality in Lean 4.

## Formal target (`lean/Utmost/Universality.lean`)

A cell `(m, n)` flips to `U★` when a Lean module under `lean/Universality/`
provides:

1. A concrete machine `U : Utmost.TM m n` (emitted via `utmost lean` and
   pinned to its standard text string).
2. A zero-`sorry` Lean proof of `Utmost.IsStandardUTM U`: a computable encoder
   from arbitrary binary Turing machines `M : TM m' 2` and finite input tapes
   `t : Tape 2` into finite initial tapes `encode M t : Tape n` and start state
   `q0 : Fin m`, such that:
   `Halts U (.running q0 (encode M t)) ↔ Halts M (.running q_init t)`.

The reusable bridge exists for 2-tag systems. `lean/Utmost/CockeMinsky.lean`
translates a binary machine, a start state and a finite tape into a 2-tag
system over `2 + 44 m` symbols and a start word, and proves
`halts_tagSystem_iff`: the system halts on the word exactly when the machine
halts. The translation lands in a normal form (`TwoTag.Normal`: the last
symbol is the only halting symbol, no production is empty, no word on the run
is shorter than two). `TwoTagUTMWitness.toStandardOfNormal` in
`lean/Utmost/TagUniversality.lean` then turns "`U` simulates 2-tag systems in
normal form, through a computable finite encoding" into
`StandardUTMWitness U`. So a universality proof for a machine in Rogozhin's
family only has to simulate tag systems.

The Neary–Woods machines simulate bi-tag systems, and the same bridge exists
for those. `lean/Utmost/BiTag.lean` has the model, following
`src/universal/bitag.rs`. `lean/Utmost/TagToBiTag.lean` translates a 2-tag
system over `k` symbols into a bi-tag system over `k + 1` data and `k + 2`
control symbols, and with Cocke–Minsky a binary machine with `m` states into
one over `3 + 44 m` and `4 + 44 m`; `halts_machineSystem_iff` is the halting
equivalence. The translation lands in `BiTag.Normal`: the last control symbol
is the only halting one and is not the only control symbol, and the word is a
configuration (exactly one control symbol) of at least three symbols.
`BiTagUTMWitness.toStandardOfNormal` in `lean/Utmost/BiTagUniversality.lean`
turns "`U` simulates bi-tag systems in normal form" into
`StandardUTMWitness U`. No machine has been proved against either bridge yet.

The first machine proved this way is Kudlek and Rogozhin's `(3, 9)`:
`lean/Universality/M3N9.lean` gives `M3N9.witness : StandardUTMWitness
M3N9.machine`. Its proof follows the machine's three stages (count the code of
the first symbol, copy the production it selects, restore), each as a sweep
invariant over `lean/Utmost/Sweep.lean`.

The first against the bi-tag bridge is Neary and Woods's `(5, 5)`:
`lean/Universality/M5N5.lean` gives `M5N5.uniformWitness : UniformUTMWitness
M5N5.machine`. Its cycle is count, print, restore, over the same sweep
lemmas. What the other three machines of that paper share with it (the layout
of the encoded system, the numbering of its entries, and the step from cycles
to halting) is in `lean/Utmost/NearyWoods.lean`; `notes.md` says what was
learned.

## Highest-leverage targets

The current standard UTM antichain has not moved since 2009 — and every
machine on it was designed by hand:

| Current record | Product `m·n` | Year & method | Priority targets |
|---|---:|---|---|
| `(2, 18)` | 36 | Rogozhin 1996 (2-tag) | **`(2, 17)` … `(2, 12)`** (largest slack!) |
| `(15, 2)` | 30 | Neary & Woods 2009 (bi-tag) | **`(14, 2)` … `(11, 2)`** (binary flagship) |
| `(3, 9)` | 27 | Kudlek & Rogozhin 2002 (2-tag) | **`(3, 8)`**, **`(3, 7)`** |
| `(9, 3)` | 27 | Neary & Woods 2009 (bi-tag) | **`(8, 3)`**, **`(7, 3)`** |
| `(5, 5)` | 25 | Neary & Woods 2009 (bi-tag, 22 instr) | **`(5, 4)`** (product 20) |
| `(4, 6)` | 24 | Rogozhin 1996 (2-tag, 22 instr) | **`(4, 5)`** (product 20) |
| `(6, 4)` | 24 | Neary & Woods 2009 (bi-tag) | **`(5, 4)`** (product 20) |

## Strategy notes

- **Co-design the intermediate model with the TM sweep.** Every historical jump
  came from switching the simulated model (direct → 2-tag → bi-tag). Promising
  modern candidates:
  - Variants of **bi-tag** or **binary tag** systems. Halava & Salo,
    `arXiv:2612.09469` (2026-12-06), "The Post Correspondence Problem with Four
    Pairs", announce a new simulation of cyclic tag systems by binary tag
    systems, formalised in Lean. The paper is about PCP, not about small
    universal machines; only its abstract has been read here.
  - **Finite-tape cyclic tag** (looping a finite program segment instead of
    requiring a semi-weak infinite periodic background).
  - **Tiny 2-counter / unary-arithmetic / FRACTRAN-like** machines exploiting
    how compactly small TMs perform modular-affine sweeps.
  - **Strongly universal 1D cellular automata** (no periodic ether needed).
- **Test ruthlessly in Rust before touching Lean.** Every candidate UTM +
  encoder must pass a broad battery of halting and non-halting test programs
  via `utmost` before formalization begins.

See [`baselines.md`](baselines.md) for the exact transition tables of the
current record holders and what each has been checked against, and
[`notes.md`](notes.md) for the literature check, what the bench found, and
where the known constructions have slack. [`4x5.md`](4x5.md) has the attempts on
`(4, 5)` and `(5, 4)`, which found no machine, and the point at which each
breaks.
