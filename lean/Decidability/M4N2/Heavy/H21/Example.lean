import Utmost.Reduce
import Decidability.M4N2.Heavy.H21.Rounds

/-!
# Five consecutive restarts from 30 cells

All five jumps work before any additional suffix. With just the
displayed input, the machine then escapes to the right.
-/

namespace Decidability.M4N2.Heavy.H21

open Digit Tag Utmost

def check (n : Nat) (s : Digits) : Option {e : Tag × Digits // Read s e.1 e.2} := by
  match n, s with
  | 0, _ | _, [] | _, [X] => exact none
  | _+1, X :: Y :: s => exact some ⟨(D,Y :: X :: s), .hit⟩
  | k+1, X :: X :: s =>
    exact do
      let ⟨(q,u),g⟩ ← check k s
      return ⟨(q,Y :: u), .pass g⟩
  | k+1, Y :: s =>
    exact do
      let e ← check k s
      match e with
      | ⟨(D,u),g⟩ => return ⟨(B,xxx u), .emit g⟩
      | ⟨(B,u),g⟩ =>
        let f ← check k u
        match f with
        | ⟨(B,v),h⟩ => return ⟨(D,v), .twice g h⟩
        | ⟨(D,v),h⟩ => return ⟨(B,Y :: v), .again g h⟩

theorem checked (n s u) (h : (check n s).map Subtype.val = some (B,u)) : Step u s := by
  cases e : check n s with
  | none => rw [e] at h; cases h
  | some v =>
    rw [e] at h
    have eq : v.val = (B,u) := Option.some.inj h
    have g := v.property
    rw [eq] at g
    exact g

namespace Example

def x0 : Digits := [X,X,X,X,Y,X,Y,X,Y,Y,X,Y,X,Y,X,Y,Y,X,X,X,Y]
def x1 : Digits := [Y,Y,X,X,X,Y,X,X,Y,Y,X,Y,X,Y,X,Y,Y,X,X,X,Y]
def x2 : Digits := [Y,Y,Y,X,Y,X,X,X,Y,Y,X,Y,X,Y,X,Y,Y,X,X,X,Y]
def x3 : Digits := [Y,Y,Y,Y,Y,Y,Y,Y,X,Y,X,X,Y,X,Y,Y,X,X,X,Y]
def x4 : Digits := [Y,Y,Y,X,Y,Y,Y,X,X,X,X,X,X,Y,Y,X,X,X,X,Y,X,X,X,Y]
def x5 : Digits := [Y,Y,Y,Y,Y,Y,Y,X,X,Y,Y,Y,Y,X,Y,Y,X,Y,X,X,X]

theorem five : Step x1 x0 ∧ Step x2 x1 ∧ Step x3 x2 ∧ Step x4 x3 ∧ Step x5 x4 :=
  ⟨checked 36 _ _ (by decide +kernel), checked 36 _ _ (by decide +kernel),
   checked 36 _ _ (by decide +kernel), checked 36 _ _ (by decide +kernel),
   checked 36 _ _ (by decide +kernel)⟩

theorem reaches (w) :
    Reaches table (start [] (enc x0 ++ w)) (start [] (enc x5 ++ w)) := by
  obtain ⟨a,b,c,d,e⟩ := five
  exact (step_sound a w).trans ((step_sound b w).trans ((step_sound c w).trans
    ((step_sound d w).trans (step_sound e w))))

def escaped : Config 4 2 → Bool
  | .halted _ => false
  | .running q t => closed.inN q t

theorem exit_right : escaped (run table 91 (start [] (enc x5))) = true := by decide +kernel

theorem never_halts : ¬ Halts table (start [] (enc x0)) := by
  obtain ⟨k,h⟩ := reaches []
  simp only [List.append_nil] at h
  rw [← halts_run_iff' table k, h, ← halts_run_iff' table 91]
  have e := exit_right
  generalize run table 91 (start [] (enc x5)) = c at e ⊢
  cases c with
  | halted => cases e
  | running q t => exact closed.not_halts_of_check table closed_check q t e

end Example

end Decidability.M4N2.Heavy.H21
