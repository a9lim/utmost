import Universality.M2N14.Machine
import Utmost.GrillTagUniversality

/-!
# A universal Turing machine with 2 states and 14 symbols

`witness : StandardUTMWitness machine`, through
`grillWitness : GrillTagUTMWitness machine`, for the machine

`1LA0LB3LA2RA6RA7RA8LA9LA7RA6RAaRBcLAbLAcRB_---7RA2LA2RB2LB2RA4LB5LB7RB6RB---dRAbRB---`

of ais523 (<https://codegolf.stackexchange.com/a/265539>, 2023): on a finite
tape made from a Grill Tag program and a word, started in state `B`, it halts
exactly when the program empties the word. `universality/2x14.md` has the
account of the machine and `universality/grill/lean-machine.md` the notes of
this proof.

- `M2N14/Register.lean`: the program as a register under prefix XOR, with no
  machine in it. `enc_step` is the one fact that matters: the register for a
  string of `2 ^ n` commands gives out the first command and becomes the
  register for the string rotated by one.
- `M2N14/Machine.lean`: the machine and its phases, up to `step0` and
  `step1`, which are one Grill Tag step each.
- this file: the tape, the simulation relation, the halting equivalence,
  and at the end `uniformWitness` and `witness`, which add the chain from
  binary Turing machines to Grill Tag (`Utmost/GrillTagUniversality.lean`).

The machine, Grill Tag, and the argument that Grill Tag is universal are
ais523's. The proof here follows them.

## The tape

For runs `n₀, …, nₖ` the command string is, for each run `n`, `2 n + 1`
commands "invert the word and append a one", one "invert and stop", and a
second "invert and stop", which the machine spends on unblocking the word.
Before the second stop of the last run there is padding that brings the
length to a power of two, `2 ^ size runs`; padding is ignored because the
word is blocked while it is read. `encodeTape` is, left to right,

    e   register for the command string   >   word in i/I

with the head on the `>` in state `B`. This is the encoder of
`universality/scripts/lab214/probe.py`.

## The simulation

`Sim runs a c` relates a Grill Tag configuration `a` to the machine at the
moment its head arrives in state `B` on the first `>` of the row, with the
word at rest: the register holds the command string rotated to the run the
pointer is at, the row has grown by one cell for every bit dequeued, and the
word is the word of `a`. The start is such a moment (`sim_init`), a Grill Tag
step leads from one to the next (`sim_step`), and on the empty word the
machine runs along the row and halts on the blank behind it. The machine
halts nowhere else on the way, because the relation only holds running
configurations; the two entries the emitted table fills with `halt`,
`(B, e)` and `(B, q)`, are never read.
-/

namespace Utmost

namespace M2N14

open List (replicate)

/-! ## The tape -/

/-- The register for a program has `2 ^ size runs` cells. -/
def size (runs : List Nat) : Nat := lgUp (base runs)

/-- The runs of a program with the padding that fills the register. -/
def prog (runs : List Nat) : List (Nat × Nat) := padProg (2 ^ size runs - base runs) runs

/-- The tape for a Grill Tag program and a word: the register, one `>`, and
    the word, with the head on the `>`. -/
def encodeTape (runs : List Nat) (w : List Bool) : Tape 14 :=
  Tape.atR (regL (size runs) (cmds (prog runs))) (Rt :: w.map cI)

theorem length_cmds_prog (runs : List Nat) (h : runs ≠ []) :
    (cmds (prog runs)).length = 2 ^ size runs := by
  have := le_two_pow_lgUp (base runs)
  rw [prog, length_cmds_padProg _ runs h, size]
  omega

/-! ## The simulation -/

/-- The machine at the start of the Grill Tag step from `a`: in state `B` on
    the first cell of a row of `>`, the word at rest behind the row, and in
    the register the commands from the current run on. -/
def Sim (runs : List Nat) (a : GrillTag.Config) (c : Config 2 14) : Prop :=
  ∃ (bs : List (Nat × Nat)) (g : Nat) (z : List (Fin 14)),
    bs.map Prod.fst = iter rot a.ptr runs ∧ (cmds bs).length = 2 ^ size runs ∧
    (z = [] ∨ z = [BL]) ∧
    c = .running qB (Tape.atR (regL (size runs) (cmds bs))
      (replicate (g + 1) Rt ++ (a.word.map cI ++ z)))

theorem sim_init (runs : List Nat) (w : List Bool) (h : runs ≠ []) :
    Sim runs (GrillTag.init w) (.running qB (encodeTape runs w)) := by
  refine ⟨prog runs, 0, [], map_fst_padProg _ runs, length_cmds_prog runs h, Or.inl rfl, ?_⟩
  rw [List.append_nil]
  rfl

/-- One Grill Tag step is a positive number of machine steps. -/
theorem sim_step (runs : List Nat) (h : runs ≠ []) (a : GrillTag.Config) (c : Config 2 14)
    (hs : Sim runs a c) (ha : a.word.isEmpty = false) :
    ∃ k, 0 < k ∧ Sim runs (GrillTag.step runs a) (iter (step machine) k c) := by
  obtain ⟨bs, g, z, hbs, hlen, hz, rfl⟩ := hs
  obtain ⟨word, p⟩ := a
  cases word with
  | nil => exact Bool.noConfusion (ha : true = false)
  | cons b w =>
    cases bs with
    | nil =>
      have h0 : (iter rot p runs).length = 0 := by rw [← hbs]; rfl
      rw [length_iter_rot] at h0
      exact absurd (List.eq_nil_of_length_eq_zero h0) h
    | cons x bs' =>
      obtain ⟨m, j⟩ := x
      have hm : m = GrillTag.runAt runs p := by
        rw [← headD_iter_rot runs p h, ← hbs]
        rfl
      subst hm
      have hbs' : (rot ((GrillTag.runAt runs p, j) :: bs')).map Prod.fst =
          iter rot (p + 1) runs := by
        rw [map_rot, hbs, iter_rot_succ]
      have hlen' : (cmds (rot ((GrillTag.runAt runs p, j) :: bs'))).length = 2 ^ size runs := by
        rw [length_cmds_rot]
        exact hlen
      have hc : cmds (rot ((GrillTag.runAt runs p, j) :: bs')) =
          cmds bs' ++ blk (GrillTag.runAt runs p, j) := by
        rw [rot, cmds_append, cmds, cmds, List.append_nil]
      cases b with
      | false =>
        have s := step0 (size runs) g (GrillTag.runAt runs p) j (cmds bs') (w.map cI ++ z) hlen
        obtain ⟨k, hk, hrun⟩ := s.iter_pos_of_ne (idle_ne _ _ g false _ _)
        refine ⟨k, hk, rot ((GrillTag.runAt runs p, j) :: bs'), g + 1, z, hbs', hlen', hz, ?_⟩
        refine hrun.trans ?_
        rw [hc]
        rfl
      | true =>
        have s := step1 (size runs) g (GrillTag.runAt runs p) j (cmds bs') w z hz hlen
        obtain ⟨k, hk, hrun⟩ := s.iter_pos_of_ne (idle_ne _ _ g true _ _)
        refine ⟨k, hk, rot ((GrillTag.runAt runs p, j) :: bs'), g + 1, [BL], hbs', hlen',
          Or.inr rfl, ?_⟩
        refine hrun.trans ?_
        rw [hc]
        rfl

/-- The machine halts on the tape of a Grill Tag program and a word exactly
    when the program empties the word. -/
theorem halts_iff (runs : List Nat) (w : List Bool) (h : runs ≠ []) :
    HaltsFrom machine qB (encodeTape runs w) ↔ GrillTag.Halts runs w := by
  show Halts machine (.running qB (encodeTape runs w)) ↔ _
  rw [halts_iff_iter]
  refine (halts_iff_of_simulation (GrillTag.step runs) (step machine)
    (fun a => a.word.isEmpty) Config.isHalted (Sim runs) (isHalted_step machine) ?_ ?_ ?_
    (sim_init runs w h)).trans ?_
  · rintro ⟨word, p⟩ c ⟨bs, g, z, _, _, hz, rfl⟩ ha
    have hw : word = [] := List.isEmpty_iff.mp ha
    subst hw
    rw [← halts_iff_iter]
    exact idle_halt (g + 1) _ z hz
  · rintro a c ⟨bs, g, z, _, _, _, rfl⟩ hc
    exact Bool.noConfusion (hc : false = true)
  · exact sim_step runs h
  · exact exists_congr fun k => List.isEmpty_iff

/-! ## The witness -/

/-- ais523's machine with 2 states and 14 symbols simulates Grill Tag: from
    state `B`, on a finite tape computed from the program and the word, it
    halts exactly when the program empties the word. -/
def grillWitness : GrillTagUTMWitness machine where
  startState := qB
  encodeTape := encodeTape
  correct := halts_iff

/-! ## Runs

The numbers are those of `universality/scripts/grill/machine/examples.py`,
which runs the table and the encoder of `universality/scripts/lab214/probe.py`.
A step count includes the halting step. -/

namespace Example

/-- A register of four cells gives out its string again and again: the carry
    out of the `k`-th visit, for `k` from `0` to `7`. -/
example : (List.range 8).map (fun k =>
      outAux false (iter (pxorAux false) k (enc 2 [true, false, false, true]))) =
    [true, false, false, true, true, false, false, true] := by decide

/-- The example of the Grill Tag page of the esolangs wiki: the program
    `[0, 1, 1]` empties the word `110110` at its 19th step. -/
example : (iter (GrillTag.step [0, 1, 1]) 18
      (GrillTag.init [true, true, false, true, true, false])).word ≠ [] ∧
    (iter (GrillTag.step [0, 1, 1]) 19
      (GrillTag.init [true, true, false, true, true, false])).word = [] := by decide

/-- Its tape: `e`, a register of sixteen cells, and `> I I i I I i` from the
    head on. The thirteen commands are padded with three. -/
example : size [0, 1, 1] = 4 ∧ prog [0, 1, 1] = [(0, 0), (1, 0), (1, 3)] ∧
    (encodeTape [0, 1, 1] [true, true, false, true, true, false]).left.reverse.map (·.val) =
      [10, 11, 11, 12, 12, 12, 11, 12, 11, 11, 11, 11, 11, 12, 12, 12, 12] ∧
    ((encodeTape [0, 1, 1] [true, true, false, true, true, false]).head ::
      (encodeTape [0, 1, 1] [true, true, false, true, true, false]).right).map (·.val) =
      [3, 5, 5, 4, 5, 5, 4] := by decide

/-- The machine halts on it after exactly 7959 steps. -/
example : (run machine 7958 (.running qB
      (encodeTape [0, 1, 1] [true, true, false, true, true, false]))).isHalted = false ∧
    (run machine 7959 (.running qB
      (encodeTape [0, 1, 1] [true, true, false, true, true, false]))).isHalted = true := by
  decide +kernel

/-- The empty word: one step along the row and the halt on the blank. -/
example : (run machine 1 (.running qB (encodeTape [0] []))).isHalted = false ∧
    (run machine 2 (.running qB (encodeTape [0] []))).isHalted = true := by
  decide +kernel

/-- The word `1` is empty while its grill is appended: `1`, `0`, empty. The
    machine halts after exactly 150 steps. -/
example : (iter (GrillTag.step [0]) 2 (GrillTag.init [true])).word = [] ∧
    (run machine 149 (.running qB (encodeTape [0] [true]))).isHalted = false ∧
    (run machine 150 (.running qB (encodeTape [0] [true]))).isHalted = true := by
  decide +kernel

/-- A program of one run, the grill `0`: `11`, `10`, `00`, `0`, empty. The
    machine halts after exactly 358 steps. -/
example : (iter (GrillTag.step [0]) 4 (GrillTag.init [true, true])).word = [] ∧
    (run machine 357 (.running qB (encodeTape [0] [true, true]))).isHalted = false ∧
    (run machine 358 (.running qB (encodeTape [0] [true, true]))).isHalted = true := by
  decide +kernel

/-- Through the witness: `[1, 0]` empties `1000` at its 8th step, and the
    machine halts after exactly 1288 steps. -/
example : (iter (GrillTag.step [1, 0]) 7
      (GrillTag.init [true, false, false, false])).word ≠ [] ∧
    (iter (GrillTag.step [1, 0]) 8 (GrillTag.init [true, false, false, false])).word = [] ∧
    (run machine 1287 (.running grillWitness.startState
      (grillWitness.encodeTape [1, 0] [true, false, false, false]))).isHalted = false ∧
    (run machine 1288 (.running grillWitness.startState
      (grillWitness.encodeTape [1, 0] [true, false, false, false]))).isHalted = true := by
  decide +kernel

end Example

/-! ## Universality

Grill Tag simulates binary Turing machines, through 2-tag systems and Genera
Tag (`Utmost/GrillTagUniversality.lean`), so the machine is a standard
universal Turing machine. The tape of a binary machine `M` from the state `q`
on the tape `t` is `encodeTape (GrillTag.ofMachine M) (GrillTag.wordOf M q t)`.
It is finite and far too long to write out: for the machine of one state
that halts at once the program has 91,336 runs, the word 182,672 bits and
the register `2 ^ 28` cells. -/

/-- A standard universal Turing machine with 2 states and 14 symbols, from
    the one start state `B`. -/
def uniformWitness : UniformUTMWitness machine := grillWitness.toUniform

/-- A standard universal Turing machine with 2 states and 14 symbols. -/
def witness : StandardUTMWitness machine := uniformWitness.toStandard

end M2N14

end Utmost
