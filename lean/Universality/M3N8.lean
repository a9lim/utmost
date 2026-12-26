import Universality.M3N8.Machine
import Utmost.GrillTagUniversality

/-!
# A universal Turing machine with 3 states and 8 symbols

`witness : StandardUTMWitness machine`, through
`spacedWitness : SpacedGrillWitness machine`, for the machine

`0RB1LA2LA5LA6LA3LA4LA---_7LA1RB2RC5RB6RB5LA4RB6RB_---2RC1RB5RC6RC5RA3RC5RB`

(`G38` of `universality/grill/recut-3-states.md`, 2026-12-25): on a finite
tape made from a Grill Tag program whose weight is a power of two and a
spaced word, started in state `A`, it halts exactly when the program empties
the word. `universality/grill/lean-3x8-machine.md` has the notes of this
proof.

- `M3N8/Skip.lean`: the command string of a program and the word the machine
  keeps, with no machine in them. The register is the one of
  `M2N14/Register.lean`, whose `enc_step` is used as it stands.
- `M3N8/Machine.lean`: the machine, one command at a time, up to `block_S0`,
  `block_S1` and `block_T`, which are the commands of a whole run.
- this file: the tape, the simulation relation and the halting equivalence,
  and at the end `uniformWitness` and `witness`, which add the chain from
  binary Turing machines to Grill Tag (`Utmost/GrillTagUniversality.lean`).

The program register and Grill Tag are ais523's, from the machine with 2
states and 14 symbols (`Universality/M2N14.lean`). What is new here is that
the machine neither inverts the word nor pads the program: it keeps one cell
for each pair `1 0` of a spaced word, and it is asked only for programs whose
weight is a power of two, which the translation supplies by lengthening a
run that is never read on a `1`.

## The tape

The command string of a program is, for each run `n`, one `true` and `n`
times `false` (`cmds`), so its length is the weight of the program, which is
`2 ^ size runs` by hypothesis. `encodeTape` is, left to right,

    _   register for the command string   S   mu w ++ [0] in s/t   W

with the head on the blank in state `A`. `mu w` is `w` with the `false` after
each `true` dropped: the machine keeps one cell for the pair `1 0`.

## The simulation

The machine does not run Grill Tag cell for cell. A `true` of the register
at a closed gate (`S`) dequeues; a `false` at an open gate (`T`) appends a
`1`; a `true` at an open gate appends a `0` and closes the gate; a `false`
at a closed gate does nothing. So a run `m` that reads a `1` appends `1^m`
and leaves the gate open, and the *next* run spends its `true` on the
closing `0` and dequeues nothing. Grill Tag reads the `0` that follows the
`1` at that step and does nothing either.

`Sim runs a c` relates a Grill Tag configuration `a` to the machine at rest
before the commands of the run the pointer is at, in one of two forms
(`Rel`):

- gate closed, queue `mu Q ++ [0]`, for the word `Q` of `a`;
- gate open, queue `mu Q'`, when `Q = 0 :: Q'` is the word after a `1` has
  been read: its grill is in `Q'` in full, and the machine has all of it but
  the last `0`.

The start is of the first form (`sim_init`), one Grill Tag step is the
commands of one run (`sim_step`), and on the empty word the machine dequeues
its one `0` and halts at the next dequeue (`sim_halt`). It halts nowhere
else, because the relation only holds running configurations; the second
entry the emitted table fills with `halt`, `(C, _)`, is never read.
-/

namespace Utmost

namespace M3N8

open List (replicate)
open M2N14 (enc rot iter_rot_succ length_iter_rot headD_iter_rot)

/-! ## The tape -/

/-- The tape for a Grill Tag program and a spaced word: the blank under the
    head, the register for the command string, a closed gate, the word with
    one more `false`, and the end marker. -/
def encodeTape (runs : List Nat) (w : List Bool) : Tape 8 :=
  restTape (size runs) (cmds runs) 0 false (mu w ++ [false])

/-! ## The simulation -/

/-- The gate and the queue of the machine for a Grill Tag word `Q`: closed
    with `mu Q` and one more `false`, or open, one cell behind, when `Q`
    starts with the `false` that follows a `true` just read. -/
def Rel (Q : List Bool) : Bool → List Bool → Prop
  | false, u => u = mu Q ++ [false]
  | true, u => ∃ Q1, Q = false :: Q1 ∧ u = mu Q1

/-- The machine at rest before the commands of the run the pointer of `a` is
    at. -/
def Sim (runs : List Nat) (a : GrillTag.Config) (c : Config 3 8) : Prop :=
  ∃ (g : Nat) (G : Bool) (u : List Bool),
    GrillTag.spaced a.word = true ∧ Rel a.word G u ∧
    c = Rest (size runs) (cmds (iter rot a.ptr runs)) g G u

theorem sim_init (runs : List Nat) (w : List Bool) (hw : GrillTag.spaced w = true) :
    Sim runs (GrillTag.init w) (.running qL (encodeTape runs w)) :=
  ⟨0, false, mu w ++ [false], hw, rfl, rfl⟩

/-- The program rotated to the pointer starts with the run the pointer is
    at. -/
theorem rot_split (runs : List Nat) (p : Nat) (h : runs ≠ []) :
    ∃ rs, iter rot p runs = GrillTag.runAt runs p :: rs := by
  have hh := headD_iter_rot runs p h
  cases hr : iter rot p runs with
  | nil =>
    have h0 := length_iter_rot p runs
    rw [hr] at h0
    exact absurd (List.eq_nil_of_length_eq_zero h0.symm) h
  | cons x rs =>
    rw [hr] at hh
    exact ⟨rs, by rw [← hh]; rfl⟩

/-- The string in the register at the pointer `p`: the block of the run the
    pointer is at, and the rest, which is a power of two long with it and
    comes first at the next pointer. -/
theorem string_split (runs : List Nat) (hw : GrillTag.weight runs = 2 ^ size runs) (p : Nat) :
    ∃ rs, cmds (iter rot p runs) = blk (GrillTag.runAt runs p) ++ cmds rs ∧
      (blk (GrillTag.runAt runs p) ++ cmds rs).length = 2 ^ size runs ∧
      cmds (iter rot (p + 1) runs) = cmds rs ++ blk (GrillTag.runAt runs p) := by
  obtain ⟨rs, hrs⟩ := rot_split runs p (ne_nil_of_weight runs hw)
  refine ⟨rs, by rw [hrs]; rfl, ?_, by rw [iter_rot_succ, hrs, cmds_rot]⟩
  have h := length_cmds_iter_rot p runs
  rw [hrs, length_cmds runs] at h
  rw [hw] at h
  exact h

/-- One Grill Tag step is a positive number of machine steps. -/
theorem sim_step (runs : List Nat) (hw : GrillTag.weight runs = 2 ^ size runs)
    (a : GrillTag.Config) (c : Config 3 8) (hs : Sim runs a c) (ha : a.word.isEmpty = false) :
    ∃ k, 0 < k ∧ Sim runs (GrillTag.step runs a) (iter (step machine) k c) := by
  obtain ⟨g, G, u, hsp, hrel, rfl⟩ := hs
  obtain ⟨word, p⟩ := a
  obtain ⟨rs, hstr, hlen, hnext⟩ := string_split runs hw p
  show ∃ k, 0 < k ∧ Sim runs (GrillTag.step runs ⟨word, p⟩)
    (iter (step machine) k (Rest (size runs) (cmds (iter rot p runs)) g G u))
  rw [hstr]
  cases word with
  | nil => exact Bool.noConfusion (ha : true = false)
  | cons b w =>
    cases G with
    | false =>
      cases b with
      | false =>
        have hu : u = false :: (mu w ++ [false]) := hrel
        subst hu
        obtain ⟨k, hk, hrun⟩ := block_S0 (size runs) g _ (cmds rs) (mu w ++ [false]) hlen
        refine ⟨k, hk, g + 1, false, mu w ++ [false], hsp, rfl, ?_⟩
        refine hrun.trans ?_
        show _ = Rest (size runs) (cmds (iter rot (p + 1) runs)) _ _ _
        rw [hnext]
      | true =>
        obtain ⟨w', rfl, hsp'⟩ := spaced_true_cons w hsp
        have hu : u = true :: (mu w' ++ [false]) := hrel
        subst hu
        obtain ⟨k, hk, hrun⟩ := block_S1 (size runs) g _ (cmds rs) (mu w' ++ [false]) hlen
        refine ⟨k, hk, g + 1, true, mu w' ++ [false] ++ replicate (GrillTag.runAt runs p) true,
          ?_, ⟨w' ++ grill (GrillTag.runAt runs p), rfl, ?_⟩, ?_⟩
        · show GrillTag.spaced (w' ++ grill (GrillTag.runAt runs p)) = true
          rw [spaced_append _ _ hsp']
          exact spaced_grill _
        · rw [mu_append _ _ hsp', mu_grill, List.append_assoc]
          rfl
        · refine hrun.trans ?_
          show _ = Rest (size runs) (cmds (iter rot (p + 1) runs)) _ _ _
          rw [hnext]
    | true =>
      obtain ⟨Q1, hQ, hu⟩ := hrel
      cases hQ
      subst hu
      obtain ⟨k, hk, hrun⟩ := block_T (size runs) g _ (cmds rs) (mu w) hlen
      refine ⟨k, hk, g, false, mu w ++ [false], hsp, rfl, ?_⟩
      refine hrun.trans ?_
      show _ = Rest (size runs) (cmds (iter rot (p + 1) runs)) _ _ _
      rw [hnext]

/-- On the empty word the machine halts: it dequeues the one `false` it has
    left, lets the run go by, and finds the end marker at the next dequeue. -/
theorem sim_halt (runs : List Nat) (hw : GrillTag.weight runs = 2 ^ size runs) (p : Nat)
    (c : Config 3 8) (hs : Sim runs ⟨[], p⟩ c) : Halts machine c := by
  obtain ⟨g, G, u, _, hrel, rfl⟩ := hs
  obtain ⟨rs, hstr, hlen, _⟩ := string_split runs hw p
  show Halts machine (Rest (size runs) (cmds (iter rot p runs)) g G u)
  rw [hstr]
  cases G with
  | true =>
    obtain ⟨Q1, hQ, _⟩ := hrel
    have hQ' : ([] : List Bool) = false :: Q1 := hQ
    cases hQ'
  | false =>
    have hu : u = [false] := hrel
    subst hu
    have s1 := block_S0 (size runs) g _ (cmds rs) [] hlen
    obtain ⟨s', hs'⟩ := cmds_append_blk_eq_cons rs (GrillTag.runAt runs p)
    have hlen' : (true :: s').length = 2 ^ size runs := by
      rw [← hs', List.length_append, Nat.add_comm, ← List.length_append]
      exact hlen
    rw [hs'] at s1
    exact s1.reaches.halts_of (cmd_1S_halt (size runs) s' hlen' (g + 1))

/-- The machine halts on the tape of a Grill Tag program whose weight is a
    power of two and a spaced word exactly when the program empties the
    word. -/
theorem halts_iff (runs : List Nat) (w : List Bool) (he : ∃ e, GrillTag.weight runs = 2 ^ e)
    (hw : GrillTag.spaced w = true) :
    HaltsFrom machine qL (encodeTape runs w) ↔ GrillTag.Halts runs w := by
  have hsz := weight_eq_two_pow_size runs he
  show Halts machine (.running qL (encodeTape runs w)) ↔ _
  rw [halts_iff_iter]
  refine (halts_iff_of_simulation (GrillTag.step runs) (step machine)
    (fun a => a.word.isEmpty) Config.isHalted (Sim runs) (isHalted_step machine) ?_ ?_ ?_
    (sim_init runs w hw)).trans ?_
  · rintro ⟨word, p⟩ c hs ha
    have hword : word = [] := List.isEmpty_iff.mp ha
    subst hword
    rw [← halts_iff_iter]
    exact sim_halt runs hsz p c hs
  · rintro a c ⟨g, G, u, _, _, rfl⟩ hc
    exact Bool.noConfusion (hc : false = true)
  · exact sim_step runs hsz
  · exact exists_congr fun k => List.isEmpty_iff

/-! ## The witness -/

/-- The machine with 3 states and 8 symbols simulates Grill Tag on spaced
    words and programs whose weight is a power of two: from state `A`, on a
    finite tape computed from the program and the word, it halts exactly when
    the program empties the word. -/
def spacedWitness : SpacedGrillWitness machine where
  startState := qL
  encodeTape := encodeTape
  correct := halts_iff

/-! ## Universality -/

/-- The machine with 3 states and 8 symbols is a standard universal Turing
    machine: for every binary Turing machine `M`, start state `q` and finite
    tape `t`, it halts from state `A` on a finite tape computed from `M`, `q`
    and `t` exactly when `M` halts from `q` on `t`. The tape is that of the
    Grill Tag program of `M` with run 1 lengthened until the weight is a
    power of two, and of the word of `q` and `t`. It is finite and far too
    long to write out: for the machine of one state that halts at once the
    program has 91,336 runs and the register `2 ^ 27` cells. -/
def uniformWitness : UniformUTMWitness machine := spacedWitness.toUniform

/-- The same with the start state hidden. -/
def witness : StandardUTMWitness machine := uniformWitness.toStandard

/-! ## Runs

The numbers are those of `universality/scripts/grill/lean-3x8/examples.py`,
which reads the table from the string above and builds the same tape. A step
count includes the halting step. -/

namespace Example

/-- The tape of the smallest case: `_ 1 S s W`. -/
example : (encodeTape [0] []).left = [] ∧
    ((encodeTape [0] []).head :: (encodeTape [0] []).right).map (·.val) = [0, 2, 5, 3, 7] := by
  decide

/-- The empty word: the machine dequeues its one `s` and halts at the second
    dequeue, after exactly 11 steps. -/
example : (run machine 10 (.running qL (encodeTape [0] []))).isHalted = false ∧
    (run machine 11 (.running qL (encodeTape [0] []))).isHalted = true := by
  decide +kernel

/-- The word `10` under the program `[0]`: `10`, `00`, `0`, empty. The
    machine halts after exactly 43 steps. -/
example : (iter (GrillTag.step [0]) 2 (GrillTag.init [true, false])).word ≠ [] ∧
    (iter (GrillTag.step [0]) 3 (GrillTag.init [true, false])).word = [] ∧
    (run machine 42 (.running qL (encodeTape [0] [true, false]))).isHalted = false ∧
    (run machine 43 (.running qL (encodeTape [0] [true, false]))).isHalted = true := by
  decide +kernel

/-- Two runs, weight four: `[0, 2]` empties `100` at its 4th step, and the
    machine halts after exactly 147 steps. -/
example : GrillTag.weight [0, 2] = 2 ^ 2 ∧
    (iter (GrillTag.step [0, 2]) 3 (GrillTag.init [true, false, false])).word ≠ [] ∧
    (iter (GrillTag.step [0, 2]) 4 (GrillTag.init [true, false, false])).word = [] ∧
    (run machine 146 (.running qL (encodeTape [0, 2] [true, false, false]))).isHalted = false ∧
    (run machine 147 (.running qL (encodeTape [0, 2] [true, false, false]))).isHalted = true := by
  decide +kernel

/-- The tape of `[1, 0, 0]` on `1000`: a register of four cells, the gate,
    `t s s s` for `mu 1000 ++ [0]`, and `W`. -/
example : size [1, 0, 0] = 2 ∧ cmds [1, 0, 0] = [true, false, true, true] ∧
    ((encodeTape [1, 0, 0] [true, false, false, false]).head ::
      (encodeTape [1, 0, 0] [true, false, false, false]).right).map (·.val) =
    [0, 2, 2, 1, 2, 5, 4, 3, 3, 3, 7] := by decide

/-- Through the witness: `[1, 0, 0]` empties `1000` at its 8th step, and the
    machine halts after exactly 248 steps. -/
example : (iter (GrillTag.step [1, 0, 0]) 7
      (GrillTag.init [true, false, false, false])).word ≠ [] ∧
    (iter (GrillTag.step [1, 0, 0]) 8 (GrillTag.init [true, false, false, false])).word = [] ∧
    (run machine 247 (.running spacedWitness.startState
      (spacedWitness.encodeTape [1, 0, 0] [true, false, false, false]))).isHalted = false ∧
    (run machine 248 (.running spacedWitness.startState
      (spacedWitness.encodeTape [1, 0, 0] [true, false, false, false]))).isHalted = true := by
  decide +kernel

end Example

end M3N8

end Utmost
