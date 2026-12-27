# `(2, 13)` machine simulates Grill Tag: Lean proof notes

Working notes for `lean/Universality/M2N13.lean` (target:
`Utmost.M2N13.grillWitness : GrillTagUTMWitness machine`, then
`uniformWitness`, `witness`). Started 2026-12-26. Appended as the work goes;
newest at the bottom.

## 0. Setup

- Machine, this repo's standard format, symbols `q o < > i I a A x X e p P`
  = `0 … 12` (blank = `q`), states `A`, `B` = the source's `0`, `1`:

  `cRBaLB3LA2RA6RA7RA8LA9LA7RA6RA1LAcLAbLA_1LA7RB2LA2RB2LB2RA4LB5LB7RB6RB---0RAbRB`

  Source: GitHub `haskallcurry/UTMs` (commits dated 2026-12-27 +0200), a
  Lean 4 + Mathlib proof that was read here as a description of the machine
  and not built. The table is ais523's (2, 14) with three local changes.
- Pattern: `lean/Universality/M2N14.lean` and `M2N14/{Machine,Register}.lean`.
- `M2N14/Register.lean` has no machine in it (lists of `Bool` only), and the
  source's command word (`0^(2k+1) 1 0^extra 1` per run, padding in the last
  run) and XOR encoder are the same functions as `blk`/`cmds`/`padProg`/`enc`
  there. So the register file is imported as is: `Utmost.M2N14.enc`, etc.

## 1. Design, by hand, before any Lean (2026-12-26)

Table, read off the spec string (write, move, next):

| read | A | B |
|---|---|---|
| `q` 0 | `P R B` | `o L A` |
| `o` 1 | `e L B` | `A R B` |
| `<` 2 | `> L A` | `< L A` |
| `>` 3 | `< R A` | `< R B` |
| `i` 4 | `a R A` | `< L B` |
| `I` 5 | `A R A` | `< R A` |
| `a` 6 | `x L A` | `i L B` |
| `A` 7 | `X L A` | `I L B` |
| `x` 8 | `A R A` | `A R B` |
| `X` 9 | `a R A` | `a R B` |
| `e` 10 | `o L A` | halt |
| `p` 11 | `P L A` | `q R A` |
| `P` 12 | `p L A` | `p R B` |

Against the (2, 14) proof, phase by phase:

- **Register cells and the owed `P`** (`rpass`, `carry`, `ask_pending`): the
  entries on `p P` in both states and `(A, q)` are the same, so these go
  through unchanged. `q` is now also the blank, which does not matter inside
  the register: the owed cell is a written `0`.
- **Left end.** (2, 14) has a fixed `e` with `(A, e) = e R B`. Here the left
  end is `bnd t = p^t P P` (nearest cell first) with blank tape beyond, and a
  visit in state `A` returns in state `B` just right of it with `bnd (t+1)`:
  the leftward sweep inverts it to `P^t p p`, `(A, q) = P R B` writes a new
  `P` on the blank, `(B, p) = q R A`, `(A, p) = P L A`, `(A, q) = P R B`,
  then `B` runs right over `P P^t` writing `p`. `7 + 2 t` steps. Checked by
  hand for `t = 0` and in general. The new cell is on the *left*: the whole
  boundary moves one cell out.
  So `regL n t s = ((enc n s).map cP).reverse ++ bnd t`, and every ask that
  reaches the left end (`ask_false`, `ask_true`; not `ask_pending`) takes
  `t` to `t + 1`.
- **Right end.** No written blank and no `z`: the word always ends in a
  marker, `e` at rest and `o` while it is being extended.
  - `deq1`: `A` reaches `e`, `(A, e) = o L A` (was: `A` on the blank).
  - `ext_B`: `(B, o) = A R B`, then `B` on the fresh blank, `(B, q) = o L A`
    (was `(B, o) = A R A`, `(A, _) = o L A`). Same result.
  - `ext_A`: `(A, o) = e L B` (was: writes the blank).
  - `idle_halt`: `B` runs along the row onto `e`, `(B, e)` halts.
  - `blocked_B`, `blocked_A`, `deq0`: unchanged.
- One Grill Tag step is `blk (m, j)` read off the register, and the boundary
  grows by one for each of its commands: `t` to `t + 2 m + j + 3`.

`Sim runs a c`: `∃ bs g t`, the rotated program as in (2, 14), and
`c = B @ atR (regL n t (cmds bs)) (>^(g+1) ++ word in i/I ++ [e])`.

Needed and not in `Utmost/Sweep.lean`: a step to the right from the blank
cell past the *left* end (`atL [] R`), the mirror of `step_atR_nil_left`.
Stated locally in `M2N13/Machine.lean`; nothing under `lean/Utmost/` edited.

## 2. Lean, first pass (2026-12-26)

`lean/Universality/M2N13/Machine.lean` and `lean/Universality/M2N13.lean`
written from the (2, 14) files and the design above. Both built at the first
attempt, no warnings, no `sorry`: `lake build Universality.M2N13`, 25 jobs.

What is in `M2N13/Machine.lean` (all `Reaches machine … …`; `X @ t` below is
state `X` with tape `t`):

- `machine : TM 2 13`, emitted by `cargo run --release -q -- lean <spec>
  --name machine`, spec pinned in its doc comment.
- `atL_nil_right`: one step to the right from `Tape.atL [] R`, for any
  machine. The mirror of `Reaches.atR_nil_left`; stated in this file.
- `bnd t = replicate t Pl ++ [Pu, Pu]`, and
  `reflect t R : A @ atL (bnd t) R ⟶ B @ atR (bnd (t + 1)) R`.
  Six pieces: `sweepL` over all of `bnd t`, `atL_nil_right` on the blank,
  three single steps, `sweepR` over `replicate (t + 1) Pu`.
- `regL n t s = ((enc n s).map cP).reverse ++ bnd t`.
- `ask_false n t s : A @ atL (regL n t (false :: s)) R ⟶
  B @ atR (regL n (t + 1) (s ++ [false])) R`.
- `ask_true n t s : ∃ Y, regL n (t + 1) (s ++ [true]) = Pu :: Y ∧
  A @ atL (regL n t (true :: s)) R ⟶ A @ atR (Q :: Y) R`.
- `ask_pending Y R : A @ atL (Q :: Y) R ⟶ B @ atR (Pu :: Y) R`.
- `blocked_B`, `blocked_A`, `deq0`: as in (2, 14), word for word.
- `deq1 g w X : B @ atR X (>^(g+1) ++ I :: (w in i/I ++ [e])) ⟶
  A @ atL X (>^(g+2) ++ (w in x/X ++ [o]))`.
- `ext_B g w X : B @ atR X (>^g ++ (w in x/X ++ [o])) ⟶
  A @ atL X (>^g ++ (ext w in x/X ++ [o]))`.
- `ext_A g w X : A @ atR X (>^(g+1) ++ (w in x/X ++ [o])) ⟶
  A @ atL X (>^g ++ < :: (¬w in i/I ++ [e]))`.
- `idle_halt g X : Halts machine (B @ atR X (>^g ++ [e]))`.
- `ignore_loop`, `extend_loop`: `k` answers in state `B`, `t` to `t + k`.
- `tail`: `t` to `t + j + 1`.
- `step0`, `step1`: one Grill Tag step, register string `blk (m, j) ++ s` to
  `s ++ blk (m, j)`, left end `t` to `t + (2 m + j + 3)`, row `g + 1` to
  `g + 2`.

What changed against `M2N14/Machine.lean`, in full: `reflect` and
`atL_nil_right` are new; `regL`, the asks, the loops, `tail`, `step0`,
`step1` carry `t`; the `z = [] ∨ z = [BL]` argument and `atR_blank` are gone
because the right end is always `e` or `o`; `deq1` turns at `e`; `ext_B`
takes its second step in state `B` on the blank; `ext_A` writes `e`. `rpass`,
`carry`, `RPass.cons` are unchanged.

In `M2N13.lean`: `size`, `prog`, `encodeTape`, `Sim` (with `∃ t`), `sim_init`,
`sim_step`, `halts_iff`, `grillWitness`, examples, `uniformWitness`,
`witness`. `encodeTape runs w = atR (regL (size runs) 0 (cmds (prog runs)))
(Rt :: (w.map cI ++ [E]))`: the source's start tape `P P W > Q e`, with the
same `W` (same command word, same XOR encoder).

Examples, `decide +kernel`, numbers from the coordinator's Python harness
(`g13.py`): `[1, 0]` on `1` has tape `PPppPpPPpP>Ie` and halts after exactly
2488 steps, the count the source's README gives; `[0]` on the empty word 2;
`[0]` on `1` 254; `[0]` on `11` 694; `[1, 0]` on `1000` 2472; `[0, 1, 1]` on
`110110` 18255. A count includes the halting step.

Axioms: `#print axioms Utmost.M2N13.witness` gives `[propext, Quot.sound]`,
and the same for `uniformWitness`, `grillWitness`, `halts_iff`, `reflect`,
`step0`, `step1`. `grillWitness.encodeTape` evaluates under `#eval`.

Against the source: nothing in it was found wrong. Its phase structure is
the one proved here (its `reflect`, `7 + 2 t` steps, is `reflect` above
without the count). Two differences of convention, neither a discrepancy: its
halting entry `(1, e)` writes `e` and moves left before halting, where `.halt`
here leaves the tape as it is, and both count that step; its symbol order
puts `p` first, ours puts the blank `q` first.

## 3. Closed (2026-12-26)

- `import Universality.M2N13` added to `lean/Universality.lean`. Default
  `cd lean && lake build`: 140 jobs, completed, no warnings (138 before, plus
  the two new modules).
- `#print axioms Utmost.M2N13.witness`:
  `'Utmost.M2N13.witness' depends on axioms: [propext, Quot.sound]`.
- No `sorry`, no `noncomputable`, no Mathlib, nothing under `lean/Utmost/` or
  `lean/Universality/M2N14*` edited. `README.md` and `docs/STATUS.md` not
  touched (the coordinator's). Not committed.
- The rest of the source's Grill Tag half was read after the proof was done
  (`Encoder`, `Commands`, `Interpreter`, `Example`): its `encode`, `fill`,
  `word`, `depth` (`Nat.clog 2`) are `enc`, `padProg`, `cmds`, `size` here, so
  `encodeTape` is its `init` tape symbol for symbol. Checked in Lean on one
  instance only (`[1, 0]`, `1`: the tape and the 2488 steps); for the rest
  this is by reading the definitions. Its invariant also counts left-end
  visits and consumed bits, as `Sim` does with `t` and `g`.

Not verified here: that the source's own project builds or that its theorems
say what its README says (it was not built or run); its chain from binary
machines to Grill Tag, which this proof does not use (`uniformWitness` goes
through this repository's `GrillTagUTMWitness.toUniform`).
