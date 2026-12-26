# `(2, 14)` machine simulates Grill Tag: Lean proof notes

Working notes for `lean/Universality/M2N14.lean` (target:
`Utmost.M2N14.grillWitness : GrillTagUTMWitness machine`). Started
2026-12-25. Appended as the work goes; newest at the bottom.

## 0. Setup (read so far)

- Model: `lean/Utmost/GrillTag.lean` (`grill`, `GrillTag.step`, `Halts`,
  `GrillTagUTMWitness`). Not edited.
- Machine: symbols `_ o < > i I a A x X e p P q` = `0 … 13`, states `A`, `B`
  = the answer's `0`, `1`. Start state `B` on a single `>`.
- Tools: `Utmost/Sweep.lean` (`Tape.atR`/`atL`, `Reaches`, `sweepR/L`),
  `Utmost/Simulation.lean` (`halts_iff_of_simulation`).

## 1. Design (by hand, before any Lean) — 2026-12-25

Symbol names in Lean: `BL O LT GT Il Iu Al Au Xl Xu E Pl Pu Q` = `0 … 13`;
states `qA = 0`, `qB = 1`. Unused entries `(B, e)`, `(B, q)` are `.halt` in
the emitted literal; the proof never reads them.

### 1.1 Register (pure)

- `pxorAux c l`: prefix XOR with carry-in `c`; `outAux c l`: carry-out
  (`c` xor everything). Both split over `++`.
- `enc n s` (for `|s| = 2ⁿ`): `enc 0 s = s`,
  `enc (n+1) s = enc n (A xor B) ++ enc n B` with `A, B` the halves
  (`take`/`drop` at `2ⁿ`). Mirrors `xor_encode` of `probe.py`.
- **Key lemma `enc_step`** (one structural induction on `n`, no induction
  over time): for `|a :: s| = 2ⁿ` and any carry `c`,
  `pxorAux c (enc n (a :: s)) = enc n (s ++ [c ^^ a])` and
  `outAux c (enc n (a :: s)) = c ^^ a`.
  So the register is a queue: an ask reads the head of `s` and rotates it to
  the back. Proof of the step: `a :: s = (a :: A1) ++ (b :: B1)`; left half
  `enc n ((a^^b) :: A1 xor B1)` with carry `c` gives
  `enc n (A1 xor B1 ++ [c^^a^^b])` and carry-out `c^^a^^b`; right half
  `enc n (b :: B1)` with that carry gives `enc n (B1 ++ [c^^a])`; and
  `(A1 ++ [b]) xor (B1 ++ [c^^a]) = A1 xor B1 ++ [b^^c^^a]`.

### 1.2 Register on the machine

Register cells `Pu` = true, `Pl` = false, left to right after `E`.
`regL n s = ((enc n s).map cell).reverse ++ [E]` (nearest cell first).

- `rpass` (rightward pass, induction on the list): from `B` on the first of
  the cells already inverted by the leftward sweep, with a carry `c` folded
  into the first cell, the machine leaves either in `B` past the last cell
  with `pxorAux c r` written (carry-out false), or in `A` past the last cell
  with `Q` in the last cell in place of `Pu` (carry-out true).
- `ask_false`: `|false :: s| = 2ⁿ` ⟹
  `A @ atL (regL n (false :: s)) R  ⟶  B @ atR (regL n (s ++ [false])) R`.
- `ask_true`: `|true :: s| = 2ⁿ` ⟹ `∃ Y, regL n (s ++ [true]) = Pu :: Y ∧
  A @ atL (regL n (true :: s)) R ⟶ A @ atR (Q :: Y) R`.
- `ask_pending`: `A @ atL (Q :: Y) R ⟶ B @ atR (Pu :: Y) R` (one step).

Register bit true = leave in `A` = ais's "0 command" (invert and stop).

### 1.3 Right half (X = anything left of the row; z = `[]` or `[BL]`)

`wordI/A/X w = w.map cI/cA/cX`. Row = `GT^g` then 0, 1 or 2 `LT`.

- R1 `blocked_B`: `B @ atR X (GT^g ++ LT :: T) ⟶ A @ atL X (GT^g ++ LT :: T)`.
- R2 `blocked_A`: `A @ atR X (GT^g ++ LT :: T) ⟶ A @ atL X (GT^(g+1) ++ T)`.
- R3 `deq0`: `B @ atR X (GT^(g+1) ++ Il :: T) ⟶ A @ atL X (GT^g ++ LT :: LT :: T)`.
- R4 `deq1`: `B @ atR X (GT^(g+1) ++ Iu :: wordI w ++ z) ⟶
  A @ atL X (GT^(g+2) ++ wordX w ++ [O])`.
- R5 `ext_B`: `B @ atR X (GT^g ++ wordX w ++ [O]) ⟶
  A @ atL X (GT^g ++ wordX (¬w ++ [true]) ++ [O])`.
- R6 `ext_A`: `A @ atR X (GT^(g+1) ++ wordX w ++ [O]) ⟶
  A @ atL X (GT^g ++ LT :: wordI (¬w) ++ [BL])`.
- R7 `idle_halt`: `B @ atR X (GT^g ++ z)` halts.

The explicit trailing blank: `(A, o)` writes `_` and moves left, so the right
list ends in an explicit `BL` from then on. `Tape.atR L [BL] = Tape.atR L []`
by `rfl`, so one parameter `z ∈ {[], [BL]}` covers both.

### 1.4 The command stream and the invariant

Block of a run `m` with pad `j`, in register polarity (true = `A` = "0"):
`blk (m, j) = F^(2m+1) ++ [T] ++ F^j ++ [T]`. `seq bs = flatten (bs.map blk)`.
Program `padProg pad runs`: `(n, 0)` for every run but the last, `(n, pad)`
for the last (as `commands` in `probe.py`). `2ⁿ = Σ(2nᵢ+3) + pad`.

Invariant at Grill Tag config `⟨w, p⟩` (the moment the spurious `B` after the
closing "0" arrives; also exactly the start configuration):

    ∃ bs g z,  bs.map fst = rot^p runs  ∧  |seq bs| = 2ⁿ  ∧  z ∈ {[], [BL]}  ∧
      cfg = B @ atR (regL n (seq bs)) (GT^(g+1) ++ wordI w ++ z)

One Grill Tag step, `bs = (m, j) :: bs'`, `m = runAt runs p`:

- bit 0: R3; (ask_false; R1)×(2m+1); ask_true; R2; then the *tail*.
- bit 1: R4; (ask_false; R5)×(2m+1); ask_true; R6; then the *tail*.
  `¬ ext^(2m+1) w = w ++ grill m` where `ext w = ¬w ++ [true]`.
- tail (from `A @ atL (Q :: Y) (GT^g ++ LT :: T)`, blocked, pending):
  ask_pending; R1; (ask_false; R1)×j; ask_true; R2; ask_pending.
  Ends `B @ atR (regL n (seq (bs' ++ [(m, j)]))) (GT^(g+1) ++ T)`.

Row: `g+1` `>` before the step, `g+2` after, in both cases.
Halting: word `[]` ⟹ R7. Converse: related machine configs are running, so
`hback` of `halts_iff_of_simulation` is vacuous.

Pure side lemma: `runAt runs p = (rot^p runs).headD 0`.

## 2. Progress log

- **Register.lean done** (`lean/Universality/M2N14/Register.lean`, checks
  clean with `lake env lean`, no warnings). Proved: `pxorAux_append`,
  `outAux_append`, `enc_append`, `length_enc`, **`enc_step`** (the queue
  lemma, with carry), `enc_visit` (no-carry corollary in the cell-by-cell
  form the machine lemma wants), `headD_iter_rot`
  (`(rot^p runs).headD 0 = runAt runs p`), `map_fst_padProg`,
  `length_cmds_padProg` (`= base runs + pad`), `length_cmds_rot`,
  `le_two_pow_lgUp`, `map_not_iter_ext`
  (`¬ ext^(2m+1) w = w ++ grill m`). Names: the flattened command string is
  `cmds` (not `seq`), `base runs = Σ (2n+3)`.
- Lean 4.32 notes: inside a tactic `match`, arms are tactic blocks (no `by`);
  `List.getD_append` does not exist, `List.getElem?_append_left h` does;
  `simp` turns nested `map` into `map (f ∘ g)`, so `map_not_not` is proved
  with `rw`.
- **Machine.lean done** (`lean/Universality/M2N14/Machine.lean`; builds with
  `lake build Universality.M2N14.Machine`, no warnings, first try). Contains
  the emitted `machine`, symbol names (`Lf`/`Rt` for `<`/`>`, since `LT`/`GT`
  are taken in Lean), `RPass`/`carry`/`rpass`/`ask_reg`, `regL`,
  `ask_false`/`ask_true`/`ask_pending`, the seven word lemmas of 1.3,
  `ignore_loop`, `extend_loop`, `tail`, **`step0`**, **`step1`** (one Grill
  Tag step each, as `Reaches`), `idle_ne` (the two ends of a step differ, for
  positivity). `rpass` is stated with the first *new* bit `x` instead of a
  carry and a first old bit, which removes every `^^` from the machine side.
- Open after this: `#print axioms step0` shows `Classical.choice`; find the
  source (suspects: `omega`, a `simp` lemma) and remove it if cheap. Then the
  assembly (`halts_iff`, `grillWitness`) and the `decide` examples.
- `Classical.choice` came from `simp` in `xorL_append` and `enc_step`
  (`simp at h` on impossible length equations, `simp` closing list
  equalities); replaced by `absurd h (Nat.succ_ne_zero _)`, `rfl`, and
  `simp only`. `omega` is clean. After that nothing under `step0`/`step1`
  uses it.
- **Assembly done** (`lean/Universality/M2N14.lean`): `size`, `prog`,
  `encodeTape`, `Sim`, `sim_init`, `sim_step`, `halts_iff`, `grillWitness`.
  Checks clean. Positivity of a step via `Reaches.iter_pos_of_ne` and
  `idle_ne`. Lean notes: `by decide` fails on goals with free variables;
  for `true = false` hypotheses use `Bool.noConfusion (h : true = false)`.
- **Examples added and passing** (`namespace Example` in `M2N14.lean`,
  `decide` / `decide +kernel`): a 4-cell register's outputs over two
  periods; the wiki example `[0, 1, 1]` on `110110` (Grill Tag empties the
  word at step 19; the tape literal equals `probe.py`'s; the machine is
  running after 7958 steps and halted after 7959); the empty word (2 steps);
  `[0]` on `11` (4 dequeues, 358 steps); `[1, 0]` on `1000` through
  `grillWitness.encodeTape` (8 dequeues, 1288 steps). The numbers come from
  `universality/scripts/grill/machine/examples.py`, which imports
  `lab214/probe.py`. (First version of that script hung: `grill_steps` never
  returns on a system that does not halt, and `[2]` on `010` does not. The
  reference loop is bounded now.)

## 3. State at the end — 2026-12-25

Everything is proved; there is no `sorry`.

    cd lean && lake build Universality.M2N14
    ✔ [9/9] Built Universality.M2N14 (2.9s)
    Build completed successfully (9 jobs).

    #print axioms Utmost.M2N14.grillWitness
    'Utmost.M2N14.grillWitness' depends on axioms: [propext, Quot.sound]

`encodeTape` is computable and depends on `propext` only (from the `Fin 14`
literals and a `match`, as `M3N9.encodeTape` does).

Files:

- `lean/Universality/M2N14/Register.lean` (337 lines): pure part.
- `lean/Universality/M2N14/Machine.lean` (641 lines): machine and phases.
- `lean/Universality/M2N14.lean` (234 lines): `encodeTape`, `Sim`,
  `halts_iff`, `grillWitness`, examples.
- `universality/scripts/grill/machine/examples.py`: numbers for the examples.

Not done, on purpose: `lean/Universality.lean` does not import the module
(the assembler does that), and nothing outside the files above was touched.

### What the statement is

    def grillWitness : GrillTagUTMWitness machine
      startState := qB                                    -- state B, index 1
      encodeTape runs w :=
        Tape.atR (regL (size runs) (cmds (prog runs))) (Rt :: w.map cI)
      correct : ∀ runs w, runs ≠ [] →
        (HaltsFrom machine qB (encodeTape runs w) ↔ GrillTag.Halts runs w)

`size runs = lgUp (base runs)` is the least `n` with `Σ(2nᵢ+3) ≤ 2ⁿ`, and
`prog runs` puts the padding `2ⁿ − Σ(2nᵢ+3)` in the last run, exactly as
`commands` of `probe.py`.

### Remarks on `Utmost/GrillTag.lean`

Nothing wrong and nothing awkward enough to work around. Two things the
proof needed that the model does not state, both now in `Register.lean`:

- the pointer form `runAt runs p = runs.getD (p % runs.length) 0` against a
  rotating program: `headD_iter_rot : (iter rot p runs).headD 0 = runAt runs p`;
- `Halts` is stated with `.word = []`, and `halts_iff_of_simulation` wants a
  `Bool`; `List.isEmpty_iff` bridges them in one line.

### Where the hand design changed in Lean

- `rpass` takes the first *new* bit rather than a carry and an old bit.
- The trailing written blank (after the first "stop extending") is a
  parameter `z ∈ {[], [BL]}` of `deq1`, `idle_halt`, `step1` and `Sim`.
- Positivity of a simulated step is by `idle_ne` (the two configurations
  differ in the cell after the row), not by exhibiting a first step.

Added after the summary above: one more example, `[0]` on `1` (the word is
empty while its grill is appended; 2 dequeues, 150 machine steps), in both
`examples.py` and `M2N14.lean`. Rebuilt: same last line, same axioms.
`M2N14.lean` is now 241 lines.
