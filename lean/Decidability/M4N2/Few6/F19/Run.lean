import Decidability.M4N2.Few6.F19.Rules

/-!
# The two-letter recursion of #19

Use X for 1 and Y for 01 in the left word. The only rule that
increases the weight of the input directly is the odd run of X
at the end. Nothing is assumed about growth inside another call.
-/

namespace Decidability.M4N2.Few6.F19

open Decidability.M4N2.BDScan

abbrev X (w : Word) := O :: w
abbrev Y (w : Word) := I :: w
abbrev xs := zeros
abbrev ys := ones
abbrev XX (w : Word) := X (X w)
abbrev XY (w : Word) := X (Y w)
abbrev T (w : Word) := X (Y (Y w))

inductive Run : Word → Option Word → Prop where
  | nil : Run [] none
  | oddEnd (n) : Run (xs (2*n+1) []) (some (XX (ys n [])))
  | evenEnd (n) : Run (xs (2*n+2) []) none
  | lastY (n) : Run (Y (xs n [])) none
  | odd (n w) : Run (xs (2*n+1) (Y w)) (some (XX (ys n (X w))))
  | even (n w) {t} : Run (ys n (X w)) t →
      Run (xs (2*n+2) (Y w)) (t.map XY)
  | single (n w) {t} : Run w t →
      Run (Y (xs (2*n+1) (Y w))) (t.map fun v => X (ys (n+2) v))
  | abort (n w) : Run w none → Run (Y (xs (2*n) (Y w))) none
  | twice (n w v) {t} : Run w (some v) → Run (ys (n+1) v) t →
      Run (Y (xs (2*n) (Y w))) (t.map Y)

def Totality := ∀ w, ∃ t, Run w t

def enc : Word → Word → Word
  | [], r => r
  | i :: x, r => if i = O then I :: enc x r else U (enc x r)

theorem enc_xs (k x r) : enc (xs k x) r = ones k (enc x r) := by
  induction k with
  | zero => rfl
  | succ _ h => exact congrArg (I :: ·) h

theorem enc_ys (k x r) : enc (ys k x) r = alts k (enc x r) := by
  induction k with
  | zero => rfl
  | succ _ h => exact congrArg U h

theorem pureY (n) : Pass (alts n []) none := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => exact empty
    | 1 => exact last 1 [] (fun _ => ⟨2,rfl⟩)
    | n+2 => exact abort 0 _ (ih n (by omega))

theorem pure {w t} (h : Run w t) : Pass (enc w []) (t.map (enc · [])) := by
  induction h with
  | nil => exact empty
  | oddEnd n =>
    rw [enc_xs]
    change Pass _ (some (J (enc (ys n []) [])))
    rw [enc_ys]
    exact odd _ _ _ bNil
  | evenEnd n =>
    rw [enc_xs]
    exact even _ _ _ bNil (pureY n)
  | lastY k =>
    change Pass (U (enc (xs k []) [])) none
    rw [enc_xs]
    exact last (k+1) [] (fun _ => ⟨2,rfl⟩)
  | odd n w =>
    rw [enc_xs]
    change Pass _ (some (J (enc (ys n (X w)) [])))
    rw [enc_ys]
    exact odd n _ _ (bZero _)
  | @even n w t _ ih =>
    rw [enc_xs,enc_ys] at *
    cases t <;> exact even _ _ _ (bZero _) ih
  | @single n w t _ ih =>
    change Pass (U (enc (xs (2*n+1) (Y w)) [])) _
    rw [enc_xs]
    cases t with
    | none => exact single (n+1) _ ih
    | some v =>
      change Pass _ (some (I :: enc (ys (n+2) v) []))
      rw [enc_ys]
      exact single (n+1) _ ih
  | abort n w _ ih =>
    change Pass (U (enc (xs (2*n) (Y w)) [])) none
    rw [enc_xs]
    exact abort n _ ih
  | @twice n w v t _ _ ih jh =>
    change Pass (U (enc (xs (2*n) (Y w)) [])) _
    rw [enc_xs]
    rw [enc_ys] at jh
    cases t <;> exact twice n _ _ ih jh

end Decidability.M4N2.Few6.F19
