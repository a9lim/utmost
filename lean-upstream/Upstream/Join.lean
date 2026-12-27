import UTMs.Binary.Basic
import Utmost.Universality

/-!
# The binary machines of `haskallcurry/UTMs` and the machines of this repository

The two models are the same machine written twice. Upstream
(`UTMs/Machine.lean`, `UTMs/Binary/Basic.lean`) a tape is a list of bits to
the left of the head, the bit under it and a list to the right, nearest cell
first, with `false` beyond; a table is partial, and an undefined instruction
stops the machine. Here (`Utmost/TM.lean`) a tape is the same three parts
over `Fin 2` with `0` beyond, and the table has a halt, which takes one step.

`halts_join` carries halting from one model to the other for any two machines
with the same table (`SameTable`), and `toBinary` writes a machine of this
repository as a machine upstream. Nothing here depends on which machine it
is; `Upstream/M13N2.lean` uses both directions.
-/

namespace Upstream

open UTMs

/-! ## Cells, moves and tapes -/

def bit : Bool → Fin 2
  | false => ⟨0, by omega⟩
  | true => ⟨1, by omega⟩

def unbit (s : Fin 2) : Bool := s.val == 1

def dir : UTMs.Dir → Utmost.Dir
  | .left => .L
  | .right => .R

def undir : Utmost.Dir → UTMs.Dir
  | .L => .left
  | .R => .right

/-- A tape upstream as a tape here: the same cells in the same places. -/
def tape (t : UTMs.Tape Bool) : Utmost.Tape 2 :=
  { left := t.left.map bit, head := bit t.read, right := t.right.map bit }

def untape (t : Utmost.Tape 2) : UTMs.Tape Bool :=
  ⟨t.left.map unbit, unbit t.head, t.right.map unbit⟩

theorem bit_unbit : ∀ s : Fin 2, bit (unbit s) = s := by decide

theorem dir_undir (d : Utmost.Dir) : dir (undir d) = d := by
  cases d <;> rfl

theorem map_bit_unbit (l : List (Fin 2)) : (l.map unbit).map bit = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, bit_unbit, ih]

theorem tape_untape (t : Utmost.Tape 2) : tape (untape t) = t := by
  rcases t with ⟨l, h, r⟩
  simp only [tape, untape, map_bit_unbit, bit_unbit]

/-- Writing a bit and moving is the same on both tapes, the blank included. -/
theorem tape_move (t : UTMs.Tape Bool) (w : Bool) (d : UTMs.Dir) :
    tape (t.move false w d) = Utmost.Tape.move (dir d) { tape t with head := bit w } := by
  rcases t with ⟨l, z, r⟩
  cases d
  · cases l <;> rfl
  · cases r <;> rfl

/-! ## Tables -/

/-- An instruction upstream as an entry of a table here, with the states
    named by `e`: the undefined instruction is the halt. -/
def entry {Q : Type} {m : Nat} (e : Q → Fin m) : Option (Binary.Action Q) → Utmost.Action m 2
  | none => .halt
  | some a => .step (bit a.write) (dir a.move) (e a.next)

/-- An entry of a table here as an instruction upstream. -/
def unentry {m : Nat} : Utmost.Action m 2 → Option (Binary.Action (Fin m))
  | .halt => none
  | .step w d q => some ⟨unbit w, undir d, q⟩

theorem entry_unentry {m : Nat} (a : Utmost.Action m 2) : entry id (unentry a) = a := by
  cases a with
  | halt => rfl
  | step w d q =>
    show Utmost.Action.step (bit (unbit w)) (dir (undir d)) q = .step w d q
    rw [bit_unbit, dir_undir]

/-- `M` here has the table of `B` upstream, entry for entry. -/
def SameTable {Q : Type} {m : Nat} (B : Binary.Machine Q) (M : Utmost.TM m 2) (e : Q → Fin m) :
    Prop :=
  ∀ q b, M.trans (e q) (bit b) = entry e (B.table q b)

/-- A machine of this repository as a binary machine upstream. -/
def toBinary {m : Nat} (M : Utmost.TM m 2) : Binary.Machine (Fin m) where
  states := List.finRange m
  covers := List.mem_finRange
  table q b := unentry (M.trans q (bit b))

theorem same_toBinary {m : Nat} (M : Utmost.TM m 2) : SameTable (toBinary M) M id :=
  fun q b => (entry_unentry (M.trans q (bit b))).symm

/-! ## Steps and halting -/

/-- What an entry of a table does to a running configuration. -/
def act {m : Nat} (t : Utmost.Tape 2) : Utmost.Action m 2 → Utmost.Config m 2
  | .halt => .halted t
  | .step w d q => .running q (Utmost.Tape.move d { t with head := w })

theorem step_running {m : Nat} (M : Utmost.TM m 2) (q : Fin m) (t : Utmost.Tape 2) :
    Utmost.step M (.running q t) = act t (M.trans q t.head) := by
  cases h : M.trans q t.head <;> simp only [Utmost.step, h, act]

section Join

variable {Q : Type} {m : Nat} {B : Binary.Machine Q} {M : Utmost.TM m 2} {e : Q → Fin m}

/-- A configuration upstream as a running configuration here. -/
def conf (e : Q → Fin m) (c : Binary.Config Q) : Utmost.Config m 2 :=
  .running (e c.state) (tape c.tape)

theorem step_eq (B : Binary.Machine Q) (c : Binary.Config Q) :
    B.step c = (B.table c.state c.tape.read).map (Binary.execute c.tape) := rfl

theorem step_conf (h : SameTable B M e) (c : Binary.Config Q) :
    Utmost.step M (conf e c) = act (tape c.tape) (entry e (B.table c.state c.tape.read)) :=
  (step_running M _ _).trans (congrArg (act (tape c.tape)) (h c.state c.tape.read))

/-- Where upstream has no step, the machine here takes its halt. -/
theorem step_none (h : SameTable B M e) {c : Binary.Config Q} (hc : B.step c = none) :
    Utmost.step M (conf e c) = .halted (tape c.tape) := by
  rw [step_conf h]
  cases hb : B.table c.state c.tape.read with
  | none => rfl
  | some a =>
    rw [step_eq, hb] at hc
    simp at hc

/-- One step upstream is one step here. -/
theorem step_some (h : SameTable B M e) {c c' : Binary.Config Q} (hc : B.step c = some c') :
    Utmost.step M (conf e c) = conf e c' := by
  rw [step_conf h]
  cases hb : B.table c.state c.tape.read with
  | none =>
    rw [step_eq, hb] at hc
    simp at hc
  | some a =>
    rw [step_eq, hb] at hc
    have hc' : Binary.execute c.tape a = c' := Option.some.inj hc
    rw [← hc']
    exact congrArg (Utmost.Config.running (e a.next)) (tape_move c.tape a.write a.move).symm

theorem halts_of_step {c : Utmost.Config m 2} (h : Utmost.Halts M (Utmost.step M c)) :
    Utmost.Halts M c := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, hk⟩

/-- Two machines with the same table halt on the same configurations. -/
theorem halts_join (h : SameTable B M e) (c : Binary.Config Q) :
    Halts B.step c ↔ Utmost.Halts M (conf e c) := by
  constructor
  · intro hc
    obtain ⟨z, hz, hn⟩ := UTMs.halts_iff.mp hc
    have hstop : Utmost.Halts M (conf e z) :=
      ⟨1, congrArg Utmost.Config.isHalted (step_none h hn)⟩
    clear hc hn
    induction hz using Relation.ReflTransGen.head_induction_on with
    | refl => exact hstop
    | head hab _ ih =>
      apply halts_of_step
      rw [step_some h (Option.mem_def.mp hab)]
      exact ih
  · rintro ⟨k, hk⟩
    induction k generalizing c with
    | zero => exact absurd (show false = true from hk) (by decide)
    | succ k ih =>
      have hrun : Utmost.run M (k + 1) (conf e c) =
          Utmost.run M k (Utmost.step M (conf e c)) := rfl
      rw [hrun] at hk
      cases hc : B.step c with
      | none => exact UTMs.halts_now hc
      | some c' =>
        rw [step_some h hc] at hk
        exact UTMs.halts_of_reaches (Relation.ReflTransGen.single (Option.mem_def.mpr hc))
          (ih c' hk)

end Join

/-- A machine of this repository halts from `(q, t)` exactly when it does as
    a binary machine upstream. -/
theorem halts_toBinary {m : Nat} (M : Utmost.TM m 2) (q : Fin m) (t : Utmost.Tape 2) :
    Halts (toBinary M).step ⟨q, untape t⟩ ↔ Utmost.HaltsFrom M q t := by
  have h := halts_join (same_toBinary M) ⟨q, untape t⟩
  have hc : conf id (⟨q, untape t⟩ : Binary.Config (Fin m)) = .running q t := by
    show Utmost.Config.running q (tape (untape t)) = .running q t
    rw [tape_untape]
  rw [hc] at h
  exact h

end Upstream
