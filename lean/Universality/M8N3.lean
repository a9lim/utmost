import Universality.M8N3.Machine
import Utmost.GrillTagUniversality

/-!
# A universal Turing machine with 8 states and 3 symbols

`witness : StandardUTMWitness machine`, through
`spacedWitness : SpacedGrillWitness machine`, for the machine

`0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH`

(`INV` of `universality/grill/recut-few-symbols.md`, 2026-12-25): on a finite
tape made from a Grill Tag program whose weight is a power of two and a
word, started in state `A`, it halts exactly when the program empties the
word. `universality/grill/lean-8x3-machine.md` has the notes of this proof.

- `M8N3/Program.lean`: the command string of a program, with no machine in
  it. The register is the one of `M2N14/Register.lean`, whose `enc_step` is
  used as it stands, and its size is that of `M3N8/Skip.lean`.
- `M8N3/Machine.lean`: the machine, one command at a time, up to
  `block_closed`, `block_open` and `block_halt`, which are the commands of a
  whole run.
- this file: the tape, the simulation relation and the halting equivalence,
  and at the end `uniformWitness` and `witness`, which add the chain from
  binary Turing machines to Grill Tag (`Utmost/GrillTagUniversality.lean`).

The program register and Grill Tag are ais523's, from the machine with 2
states and 14 symbols (`Universality/M2N14.lean`), and the register without
padding and the late `0` are those of the machine with 3 states and 8
symbols (`Universality/M3N8.lean`). What is new here is the layout for three
symbols: the register is swept toward the left, away from the word, so the
cells the machine has read can be left as zeros between register and word
at no cost, and the word is written with its bits inverted, so that the
entry that turns the separator into such a zero is also the one that starts
a pair at the end of the queue.

## The tape

The command string of a program is, for each run `n`, `n` times `false` and
one `true` (`cmds`), so its length is the weight of the program, which is
`2 ^ size runs` by hypothesis. `encodeTape` is, left to right,

    _   register for the command string, mirrored   _   w ++ [0], inverted

with the head on the last cell of the register in state `A`. A cell of the
word is one tape cell: a `1` is tape `0` and a `0` is tape `1`.

## The simulation

A command `false` appends the pair `1 0` when the current cell, the first
of the queue, is a `1`, and does nothing when it is a `0`. A command `true`
moves on: the separator becomes a zero, the current cell the separator, and
when the cell was a `1` a `0` is appended. So a run `n` at a `1` appends
`(1 0)^n 0` where Grill Tag appends `0 (1 0)^n`, and with one more `0` kept
at the end of the queue the two agree after every run.

`Sim runs a c` relates a Grill Tag configuration `a` to the machine at rest
before the commands of the run the pointer is at, with the queue
`a.word ++ [0]`. The start is of that form (`sim_init`), one Grill Tag step
is the commands of one run (`sim_step`), and on the empty word the machine
moves on from its one `0`, finds no cell, and halts (`sim_halt`). It halts
nowhere else, because the relation only holds running configurations.

The machine is right on every word, so the hypothesis of
`SpacedGrillWitness` that the word is spaced goes unused; `halts_iff` is
stated without it.
-/

namespace Utmost

namespace M8N3

open List (replicate)
open M2N14 (enc rot)
open M3N8 (size weight_eq_two_pow_size)

/-! ## The tape -/

/-- The tape for a Grill Tag program and a word: the register for the
    command string with the head on its last cell, the separator, and the
    word with one more `false`, inverted. -/
def encodeTape (runs : List Nat) (w : List Bool) : Tape 3 :=
  restTape (size runs) (cmds runs) 0 (w ++ [false])

/-! ## The simulation -/

/-- The machine at rest before the commands of the run the pointer of `a` is
    at, with the word of `a` and one more `false` as its queue. -/
def Sim (runs : List Nat) (a : GrillTag.Config) (c : Config 8 3) : Prop :=
  ∃ g : Nat, c = Rest (size runs) (cmds (iter rot a.ptr runs)) g (a.word ++ [false])

theorem sim_init (runs : List Nat) (w : List Bool) :
    Sim runs (GrillTag.init w) (.running qL0 (encodeTape runs w)) :=
  ⟨0, rfl⟩

/-- One Grill Tag step is a positive number of machine steps. -/
theorem sim_step (runs : List Nat) (hw : GrillTag.weight runs = 2 ^ size runs)
    (a : GrillTag.Config) (c : Config 8 3) (hs : Sim runs a c) (ha : a.word.isEmpty = false) :
    ∃ k, 0 < k ∧ Sim runs (GrillTag.step runs a) (iter (step machine) k c) := by
  obtain ⟨g, rfl⟩ := hs
  obtain ⟨word, p⟩ := a
  obtain ⟨rs, hstr, hlen, hnext⟩ := string_split runs hw p
  show ∃ k, 0 < k ∧ Sim runs (GrillTag.step runs ⟨word, p⟩)
    (iter (step machine) k (Rest (size runs) (cmds (iter rot p runs)) g (word ++ [false])))
  rw [hstr]
  cases word with
  | nil => exact Bool.noConfusion (ha : true = false)
  | cons b w =>
    cases b with
    | false =>
      obtain ⟨b', u', hu⟩ := append_singleton_eq_cons w false
      obtain ⟨k, hk, hrun⟩ := block_closed (size runs) g _ (cmds rs) b' u' hlen
      refine ⟨k, hk, g + 1, ?_⟩
      show iter (step machine) k (Rest (size runs) _ g (false :: (w ++ [false]))) =
        Rest (size runs) (cmds (iter rot (p + 1) runs)) (g + 1) (w ++ [false])
      rw [hnext, hu]
      exact hrun
    | true =>
      obtain ⟨k, hk, hrun⟩ := block_open (size runs) g (GrillTag.runAt runs p) (cmds rs)
        (w ++ [false]) hlen
      refine ⟨k, hk, g + 1, ?_⟩
      show iter (step machine) k (Rest (size runs) _ g (true :: (w ++ [false]))) =
        Rest (size runs) (cmds (iter rot (p + 1) runs)) (g + 1)
          ((w ++ grill (GrillTag.runAt runs p)) ++ [false])
      rw [hnext, hrun, grill_eq]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- On the empty word the machine halts: the commands `false` of the run go
    by, and the `true` moves on from the one `false` the machine has left and
    finds no cell. -/
theorem sim_halt (runs : List Nat) (hw : GrillTag.weight runs = 2 ^ size runs) (p : Nat)
    (c : Config 8 3) (hs : Sim runs ⟨[], p⟩ c) : Halts machine c := by
  obtain ⟨g, rfl⟩ := hs
  obtain ⟨rs, hstr, hlen, _⟩ := string_split runs hw p
  show Halts machine (Rest (size runs) (cmds (iter rot p runs)) g [false])
  rw [hstr]
  exact block_halt (size runs) g _ (cmds rs) hlen

/-- The machine halts on the tape of a Grill Tag program whose weight is a
    power of two and a word exactly when the program empties the word. -/
theorem halts_iff (runs : List Nat) (w : List Bool) (he : ∃ e, GrillTag.weight runs = 2 ^ e) :
    HaltsFrom machine qL0 (encodeTape runs w) ↔ GrillTag.Halts runs w := by
  have hsz := weight_eq_two_pow_size runs he
  show Halts machine (.running qL0 (encodeTape runs w)) ↔ _
  rw [halts_iff_iter]
  refine (halts_iff_of_simulation (GrillTag.step runs) (step machine)
    (fun a => a.word.isEmpty) Config.isHalted (Sim runs) (isHalted_step machine) ?_ ?_ ?_
    (sim_init runs w)).trans ?_
  · rintro ⟨word, p⟩ c hs ha
    have hword : word = [] := List.isEmpty_iff.mp ha
    subst hword
    rw [← halts_iff_iter]
    exact sim_halt runs hsz p c hs
  · rintro a c ⟨g, rfl⟩ hc
    exact Bool.noConfusion (hc : false = true)
  · exact sim_step runs hsz
  · exact exists_congr fun k => List.isEmpty_iff

/-! ## The witness -/

/-- The machine with 8 states and 3 symbols simulates Grill Tag on programs
    whose weight is a power of two: from state `A`, on a finite tape computed
    from the program and the word, it halts exactly when the program empties
    the word. That the word is spaced is not used. -/
def spacedWitness : SpacedGrillWitness machine where
  startState := qL0
  encodeTape := encodeTape
  correct runs w he _ := halts_iff runs w he

/-! ## Universality -/

/-- The machine with 8 states and 3 symbols is a standard universal Turing
    machine: for every binary Turing machine `M`, start state `q` and finite
    tape `t`, it halts from state `A` on a finite tape computed from `M`, `q`
    and `t` exactly when `M` halts from `q` on `t`. The tape is that of the
    Grill Tag program of `M` with run 1 lengthened until the weight is a
    power of two, and of the word of `q` and `t`. -/
def uniformWitness : UniformUTMWitness machine := spacedWitness.toUniform

/-- The same with the start state hidden. -/
def witness : StandardUTMWitness machine := uniformWitness.toStandard

/-! ## Runs

The numbers are those of `universality/scripts/grill/lean-8x3/examples.py`,
which reads the table from the string above and builds the same tape. A step
count includes the halting step. -/

namespace Example

/-- The tape of the smallest case: `_ 1 _ 1`, the head on the register's one
    cell. -/
example : ((encodeTape [0] []).left.map (·.val), (encodeTape [0] []).head.val,
    (encodeTape [0] []).right.map (·.val)) = ([0], 2, [0, 2]) := by
  decide

/-- The empty word: the machine moves on from its one `0`, finds no cell,
    and halts after exactly 9 steps. -/
example : (run machine 8 (.running qL0 (encodeTape [0] []))).isHalted = false ∧
    (run machine 9 (.running qL0 (encodeTape [0] []))).isHalted = true := by
  decide +kernel

/-- The word `10` under the program `[0]`: `10`, `00`, `0`, empty. The
    machine halts after exactly 46 steps. -/
example : (iter (GrillTag.step [0]) 2 (GrillTag.init [true, false])).word ≠ [] ∧
    (iter (GrillTag.step [0]) 3 (GrillTag.init [true, false])).word = [] ∧
    (run machine 45 (.running qL0 (encodeTape [0] [true, false]))).isHalted = false ∧
    (run machine 46 (.running qL0 (encodeTape [0] [true, false]))).isHalted = true := by
  decide +kernel

/-- A word that is not spaced, `1` under the program `[0]`: `1`, `0`, empty.
    The machine halts after exactly 31 steps. -/
example : GrillTag.spaced [true] = false ∧
    (iter (GrillTag.step [0]) 1 (GrillTag.init [true])).word ≠ [] ∧
    (iter (GrillTag.step [0]) 2 (GrillTag.init [true])).word = [] ∧
    (run machine 30 (.running qL0 (encodeTape [0] [true]))).isHalted = false ∧
    (run machine 31 (.running qL0 (encodeTape [0] [true]))).isHalted = true := by
  decide +kernel

/-- Two runs, weight four: `[0, 2]` empties `100` at its 4th step, and the
    machine halts after exactly 157 steps. -/
example : GrillTag.weight [0, 2] = 2 ^ 2 ∧
    (iter (GrillTag.step [0, 2]) 3 (GrillTag.init [true, false, false])).word ≠ [] ∧
    (iter (GrillTag.step [0, 2]) 4 (GrillTag.init [true, false, false])).word = [] ∧
    (run machine 156 (.running qL0 (encodeTape [0, 2] [true, false, false]))).isHalted = false ∧
    (run machine 157 (.running qL0 (encodeTape [0, 2] [true, false, false]))).isHalted = true := by
  decide +kernel

/-- The tape of `[1, 0, 0]` on `1000`: a register of four cells with the
    head on the last, the separator, and `0 1 1 1 1` for `1000` and one more
    `0`, inverted. -/
example : size [1, 0, 0] = 2 ∧ cmds [1, 0, 0] = [false, true, true, true] ∧
    ((encodeTape [1, 0, 0] [true, false, false, false]).left.map (·.val),
      (encodeTape [1, 0, 0] [true, false, false, false]).head.val,
      (encodeTape [1, 0, 0] [true, false, false, false]).right.map (·.val)) =
    ([1, 1, 2, 0], 2, [0, 1, 2, 2, 2, 2]) := by decide

/-- Through the witness: `[1, 0, 0]` empties `1000` at its 8th step, and the
    machine halts after exactly 273 steps. -/
example : (iter (GrillTag.step [1, 0, 0]) 7
      (GrillTag.init [true, false, false, false])).word ≠ [] ∧
    (iter (GrillTag.step [1, 0, 0]) 8 (GrillTag.init [true, false, false, false])).word = [] ∧
    (run machine 272 (.running spacedWitness.startState
      (spacedWitness.encodeTape [1, 0, 0] [true, false, false, false]))).isHalted = false ∧
    (run machine 273 (.running spacedWitness.startState
      (spacedWitness.encodeTape [1, 0, 0] [true, false, false, false]))).isHalted = true := by
  decide +kernel

end Example

end M8N3

end Utmost
