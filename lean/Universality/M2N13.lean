import Universality.M2N13.Machine
import Utmost.GrillTagUniversality

/-!
# A universal Turing machine with 2 states and 13 symbols

`witness : StandardUTMWitness machine`, through
`grillWitness : GrillTagUTMWitness machine`, for the machine

`cRBaLB3LA2RA6RA7RA8LA9LA7RA6RA1LAcLAbLA_1LA7RB2LA2RB2LB2RA4LB5LB7RB6RB---0RAbRB`

with the symbols `q o < > i I a A x X e p P` in that order, `q` the blank. On
a finite tape made from a Grill Tag program and a word, started in state `B`,
it halts exactly when the program empties the word.

The machine is the one of the repository `haskallcurry/UTMs` on GitHub
(December 2026), which gives it with a proof in Lean and Mathlib. It is
ais523's machine with 2 states and 14 symbols
(<https://codegolf.stackexchange.com/a/265539>, 2023; `Universality/M2N14.lean`)
with one symbol saved: the blank and the cell `q` of the register are one
symbol, the left end of the tape grows instead of standing still, and the
word carries a mark at its right end. The proof here is not theirs. It is the
proof of `Universality/M2N14.lean` carried over, in this repository's
definitions and without Mathlib; their sources were read for what the machine
does. `universality/grill/lean-2x13-machine.md` has the notes.

- `M2N14/Register.lean`: the program as a register under prefix XOR, with no
  machine in it, used as it stands. `enc_step` is the one fact that matters.
- `M2N13/Machine.lean`: the machine and its phases, up to `step0` and
  `step1`, which are one Grill Tag step each.
- this file: the tape, the simulation relation, the halting equivalence,
  and at the end `uniformWitness` and `witness`, which add the chain from
  binary Turing machines to Grill Tag (`Utmost/GrillTagUniversality.lean`).

## The tape

The command string of a program is that of the (2, 14) machine: for each run
`n`, `2 n + 1` commands "invert the word and append a one", one "invert and
stop", and a second "invert and stop" that unblocks the word, with padding
before the second stop of the last run to bring the length to a power of two,
`2 ^ size runs`. `encodeTape` is, left to right,

    P P   register for the command string   >   word in i/I   e

with the head on the `>` in state `B`, and blank tape on both sides.

## The simulation

`Sim runs a c` relates a Grill Tag configuration `a` to the machine at the
moment its head arrives in state `B` on the first `>` of the row, with the
word at rest: the register holds the command string rotated to the run the
pointer is at, the left end has grown by one cell for every command read,
the row has grown by one cell for every bit dequeued, and the word is the
word of `a`, with `e` behind it. The start is such a moment (`sim_init`), a
Grill Tag step leads from one to the next (`sim_step`), and on the empty word
the machine runs along the row and halts on the `e`. The machine halts
nowhere else on the way, because the relation only holds running
configurations. Every entry of the table is a step except `(B, e)`.
-/

namespace Utmost

namespace M2N13

open List (replicate)
open M2N14 (rot lgUp le_two_pow_lgUp iter_rot_succ length_iter_rot headD_iter_rot map_rot
  blk cmds cmds_append length_cmds_rot padProg map_fst_padProg base length_cmds_padProg)

/-! ## The tape -/

/-- The register for a program has `2 ^ size runs` cells. -/
def size (runs : List Nat) : Nat := lgUp (base runs)

/-- The runs of a program with the padding that fills the register. -/
def prog (runs : List Nat) : List (Nat × Nat) := padProg (2 ^ size runs - base runs) runs

/-- The tape for a Grill Tag program and a word: two cells `P`, the register,
    one `>`, the word and its `e`, with the head on the `>`. -/
def encodeTape (runs : List Nat) (w : List Bool) : Tape 13 :=
  Tape.atR (regL (size runs) 0 (cmds (prog runs))) (Rt :: (w.map cI ++ [E]))

theorem length_cmds_prog (runs : List Nat) (h : runs ≠ []) :
    (cmds (prog runs)).length = 2 ^ size runs := by
  have := le_two_pow_lgUp (base runs)
  rw [prog, length_cmds_padProg _ runs h, size]
  omega

/-! ## The simulation -/

/-- The machine at the start of the Grill Tag step from `a`: in state `B` on
    the first cell of a row of `>`, the word at rest behind the row with its
    `e`, and in the register the commands from the current run on. -/
def Sim (runs : List Nat) (a : GrillTag.Config) (c : Config 2 13) : Prop :=
  ∃ (bs : List (Nat × Nat)) (g t : Nat),
    bs.map Prod.fst = iter rot a.ptr runs ∧ (cmds bs).length = 2 ^ size runs ∧
    c = .running qB (Tape.atR (regL (size runs) t (cmds bs))
      (replicate (g + 1) Rt ++ (a.word.map cI ++ [E])))

theorem sim_init (runs : List Nat) (w : List Bool) (h : runs ≠ []) :
    Sim runs (GrillTag.init w) (.running qB (encodeTape runs w)) :=
  ⟨prog runs, 0, 0, map_fst_padProg _ runs, length_cmds_prog runs h, rfl⟩

/-- One Grill Tag step is a positive number of machine steps. -/
theorem sim_step (runs : List Nat) (h : runs ≠ []) (a : GrillTag.Config) (c : Config 2 13)
    (hs : Sim runs a c) (ha : a.word.isEmpty = false) :
    ∃ k, 0 < k ∧ Sim runs (GrillTag.step runs a) (iter (step machine) k c) := by
  obtain ⟨bs, g, t, hbs, hlen, rfl⟩ := hs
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
        have s := step0 (size runs) g (GrillTag.runAt runs p) j t (cmds bs') (w.map cI ++ [E]) hlen
        obtain ⟨k, hk, hrun⟩ := s.iter_pos_of_ne (idle_ne _ _ g false _ _)
        refine ⟨k, hk, rot ((GrillTag.runAt runs p, j) :: bs'), g + 1,
          t + (2 * GrillTag.runAt runs p + j + 3), hbs', hlen', ?_⟩
        refine hrun.trans ?_
        rw [hc]
        rfl
      | true =>
        have s := step1 (size runs) g (GrillTag.runAt runs p) j t (cmds bs') w hlen
        obtain ⟨k, hk, hrun⟩ := s.iter_pos_of_ne (idle_ne _ _ g true _ _)
        refine ⟨k, hk, rot ((GrillTag.runAt runs p, j) :: bs'), g + 1,
          t + (2 * GrillTag.runAt runs p + j + 3), hbs', hlen', ?_⟩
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
  · rintro ⟨word, p⟩ c ⟨bs, g, t, _, _, rfl⟩ ha
    have hw : word = [] := List.isEmpty_iff.mp ha
    subst hw
    rw [← halts_iff_iter]
    exact idle_halt (g + 1) _
  · rintro a c ⟨bs, g, t, _, _, rfl⟩ hc
    exact Bool.noConfusion (hc : false = true)
  · exact sim_step runs h
  · exact exists_congr fun k => List.isEmpty_iff

/-! ## The witness -/

/-- The machine with 2 states and 13 symbols simulates Grill Tag: from state
    `B`, on a finite tape computed from the program and the word, it halts
    exactly when the program empties the word. -/
def grillWitness : GrillTagUTMWitness machine where
  startState := qB
  encodeTape := encodeTape
  correct := halts_iff

/-! ## Runs

A step count includes the halting step. The count for the program `[1, 0]`
on the word `1` is the one the source repository states for its example. -/

namespace Example

/-- The left end after no visit and after three: `P P` and `P P p p p`, read
    left to right. -/
example : (bnd 0).reverse.map (·.val) = [12, 12] ∧
    (bnd 3).reverse.map (·.val) = [12, 12, 11, 11, 11] := by decide

/-- The source's example: the program `[1, 0]` on the word `1`. Its tape is
    `P P p p P p P P p P`, then `> I e` from the head on. -/
example : size [1, 0] = 3 ∧ prog [1, 0] = [(1, 0), (0, 0)] ∧
    (encodeTape [1, 0] [true]).left.reverse.map (·.val) =
      [12, 12, 11, 11, 12, 11, 12, 12, 11, 12] ∧
    ((encodeTape [1, 0] [true]).head :: (encodeTape [1, 0] [true]).right).map (·.val) =
      [3, 5, 10] := by decide

/-- Grill Tag empties that word at its 8th step, and the machine halts after
    exactly 2488 steps. -/
example : (iter (GrillTag.step [1, 0]) 7 (GrillTag.init [true])).word ≠ [] ∧
    (iter (GrillTag.step [1, 0]) 8 (GrillTag.init [true])).word = [] ∧
    (run machine 2487 (.running qB (encodeTape [1, 0] [true]))).isHalted = false ∧
    (run machine 2488 (.running qB (encodeTape [1, 0] [true]))).isHalted = true := by
  decide +kernel

/-- The empty word: one step along the row and the halt on the `e`. -/
example : (run machine 1 (.running qB (encodeTape [0] []))).isHalted = false ∧
    (run machine 2 (.running qB (encodeTape [0] []))).isHalted = true := by
  decide +kernel

/-- The word `1` is empty while its grill is appended: `1`, `0`, empty. The
    machine halts after exactly 254 steps. -/
example : (iter (GrillTag.step [0]) 2 (GrillTag.init [true])).word = [] ∧
    (run machine 253 (.running qB (encodeTape [0] [true]))).isHalted = false ∧
    (run machine 254 (.running qB (encodeTape [0] [true]))).isHalted = true := by
  decide +kernel

/-- A program of one run, the grill `0`: `11`, `10`, `00`, `0`, empty. The
    machine halts after exactly 694 steps. -/
example : (iter (GrillTag.step [0]) 4 (GrillTag.init [true, true])).word = [] ∧
    (run machine 693 (.running qB (encodeTape [0] [true, true]))).isHalted = false ∧
    (run machine 694 (.running qB (encodeTape [0] [true, true]))).isHalted = true := by
  decide +kernel

/-- The example of the Grill Tag page of the esolangs wiki: the program
    `[0, 1, 1]` empties the word `110110` at its 19th step, and the machine
    halts after exactly 18255 steps. -/
example : (iter (GrillTag.step [0, 1, 1]) 18
      (GrillTag.init [true, true, false, true, true, false])).word ≠ [] ∧
    (iter (GrillTag.step [0, 1, 1]) 19
      (GrillTag.init [true, true, false, true, true, false])).word = [] ∧
    (run machine 18254 (.running qB
      (encodeTape [0, 1, 1] [true, true, false, true, true, false]))).isHalted = false ∧
    (run machine 18255 (.running qB
      (encodeTape [0, 1, 1] [true, true, false, true, true, false]))).isHalted = true := by
  decide +kernel

/-- Through the witness: `[1, 0]` empties `1000` at its 8th step, and the
    machine halts after exactly 2472 steps. -/
example : (iter (GrillTag.step [1, 0]) 7
      (GrillTag.init [true, false, false, false])).word ≠ [] ∧
    (iter (GrillTag.step [1, 0]) 8 (GrillTag.init [true, false, false, false])).word = [] ∧
    (run machine 2471 (.running grillWitness.startState
      (grillWitness.encodeTape [1, 0] [true, false, false, false]))).isHalted = false ∧
    (run machine 2472 (.running grillWitness.startState
      (grillWitness.encodeTape [1, 0] [true, false, false, false]))).isHalted = true := by
  decide +kernel

end Example

/-! ## Universality

Grill Tag simulates binary Turing machines, through 2-tag systems and Genera
Tag (`Utmost/GrillTagUniversality.lean`), so the machine is a standard
universal Turing machine. The tape of a binary machine `M` from the state `q`
on the tape `t` is `encodeTape (GrillTag.ofMachine M) (GrillTag.wordOf M q t)`.
The program and the word are those of the (2, 14) machine and the register
has the same cells; `Universality/M2N14.lean` says how long they are. -/

/-- A standard universal Turing machine with 2 states and 13 symbols, from
    the one start state `B`. -/
def uniformWitness : UniformUTMWitness machine := grillWitness.toUniform

/-- A standard universal Turing machine with 2 states and 13 symbols. -/
def witness : StandardUTMWitness machine := uniformWitness.toStandard

end M2N13

end Utmost
