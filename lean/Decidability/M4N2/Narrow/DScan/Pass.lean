import Utmost.Local
import Utmost.Sweep
import Utmost.Cell

/-!
# Left scans returning in D for #49 and #50

The two machines differ in the writes at B0 and C1. In both
cases A on a 0 either settles or returns to the right in D.
Measure the scan from A on that 0 up to the first cell beyond
it. A 1 waiting at that cell sends D right once more and puts
a 0 at the front of the word on the left.
-/

namespace Decidability.M4N2.Narrow.DScan

open Utmost

abbrev Word := List (Fin 2)
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

theorem bit (a : Fin 2) : a = O ∨ a = I :=
  (by decide : ∀ a : Fin 2, a = O ∨ a = I) a

/-- At d = 0, `0LB---_0RC1LC_1RD1LD_1LA0RD`.
At d = 1, `0LB---_1RC1LC_1RD0LD_1LA0RD`. -/
def machine (d : Fin 2) : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step O .L 1
  | 1, 0 => .step d .R 2
  | 1, 1 => .step I .L 2
  | 2, 0 => .step I .R 3
  | 2, 1 => .step (if d == O then I else O) .L 3
  | 3, 0 => .step I .L 0
  | 3, 1 => .step O .R 3
  | _, _ => .halt

def escape (d : Fin 2) (q : Fin 4) (t : Tape 2) : Bool :=
  q == 0 && t.head == O && (t.left == [I] || (d == I && t.left == [I,I]))

abbrev Settles (d s) := Rank.Reaches (machine d) (stopAt (escape d)) s

def enter (w r : Word) : Config 4 2 := .running 3 (Tape.atR w r)
def start (w r : Word) : Config 4 2 := .running 0 ⟨w, O, r⟩

def Stops (d : Fin 2) (w : Word) := ∀ r, Settles d (start w r)
def Pass (d : Fin 2) (w x : Word) := ∀ r, Reaches (machine d) (start w r) (enter x r)

/-- A finite sequence of passes ending with a stop. -/
inductive Done (d : Fin 2) : Word → Prop where
  | stop : Stops d w → Done d w
  | next : Pass d w x → Done d x → Done d w

def zeros : Nat → Word → Word
  | 0, w => w
  | n+1, w => O :: zeros n w

theorem zeros_succ (n w) : zeros n (O :: w) = O :: zeros n w := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (O :: ·) ih

def lead (n : Nat) (w : Word) := I :: zeros n w

variable {d : Fin 2} {w x : Word}

theorem gap (w r) (d) :
    Reaches (machine d) (start (I :: O :: w) r) (start (I :: w) (I :: r)) :=
  ⟨5, rfl⟩

theorem Pass.gap (h : Pass d (I :: w) x) : Pass d (I :: O :: w) (O :: x) :=
  fun r => ((DScan.gap _ _ _).trans (h _)).trans ⟨1, by cases r <;> rfl⟩

theorem Stops.gap (h : Stops d (I :: w)) : Stops d (I :: O :: w) :=
  fun _ => Rank.reaches_of_reaches (DScan.gap _ _ _) (h _)

theorem Pass.lead (h : Pass d (I :: w) x) (n) : Pass d (DScan.lead n w) (zeros n x) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact Pass.gap ih

theorem Stops.lead (h : Stops d (I :: w)) (n) : Stops d (DScan.lead n w) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact Stops.gap ih

theorem stopI : Stops d [I] := fun _ => ⟨0, rfl⟩

theorem stopIIOI : Stops d (I :: I :: O :: I :: w) := fun _ => ⟨5, rfl⟩

theorem passNil : Pass d [] [I,d] := fun r => ⟨3, by cases r <;> rfl⟩

theorem passO : Pass d (O :: w) (I :: d :: w) := fun r => ⟨3, by cases r <;> rfl⟩

theorem forever {w} {f : Word → Word} {n}
    (h : ∀ r, run (machine d) (n+1) (start w r) = start w (f r))
    (k : Nat) (r) : (run (machine d) k (start w r)).isHalted = false := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have a := ih (f r)
    rw [← h r, ← run_add, Nat.add_comm, show k+(n+1) = k+1+n by omega, run_add] at a
    cases e : run (machine d) (k+1) (start w r) with
    | running => rfl
    | halted => rw [e, run_halted] at a; contradiction

theorem escape_sound (d q t) (h : escape d q t = true) : ¬ HaltsFrom (machine d) q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [escape, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rintro ⟨k, hk⟩
  rcases h with ⟨⟨rfl, rfl⟩, rfl | ⟨rfl, rfl⟩⟩
  · have g := forever (d := d) (w := [I]) (f := (I :: ·)) (n := 4) (fun _ => rfl) k r
    exact Bool.false_ne_true (g.symm.trans hk)
  · have g := forever (d := I) (w := [I,I]) (f := (I :: I :: O :: ·)) (n := 8) (fun _ => rfl) k r
    exact Bool.false_ne_true (g.symm.trans hk)

end Decidability.M4N2.Narrow.DScan
