import Decidability.M4N2.Few.F11.Scan

/-!
# The two-letter recursion of #11

Read X as 11 and Y as 011. On these words the input carries
one leading 1, as does a return in B. A return in C has none.

Write T for a turn and Z for crossing one zero to the right.
The recursive cases of S strip XXX or XYX, then apply TT or
TZT to the return. T can call S again on a B return.
-/

namespace Decidability.M4N2.Few.F11

abbrev X := true
abbrev Y := false
abbrev Digits := List Bool
abbrev Result := Out Digits

open Out

def bits : Digits → Word
  | [] => []
  | false :: w => O :: I :: I :: bits w
  | true :: w => I :: I :: bits w

def lift : Result → Out Word
  | stop => stop
  | b w => b (I :: bits w)
  | c w => c (bits w)

def Z : Result → Result
  | stop => stop
  | b w => c (X :: w)
  | c w => b w

theorem lift_Z (r) : lift (Z r) = zero (lift r) := by cases r <;> rfl

/-- Add XX after the first Y. If there is no Y, append YX. -/
def V : Digits → Digits
  | [] => [Y,X]
  | false :: w => Y :: X :: X :: w
  | true :: w => X :: V w

/-- The extra Z between the two turns occurs for the middle Y. -/
def mid (i : Bool) (u : Result) : Result := if i then u else Z u

mutual
/-- U combines the inner scan with the first turn. -/
inductive S : Digits → Result → Prop where
  | empty : S [] (c [Y,X])
  | front : S (Y :: w) (c (X :: V w))
  | lone : S [X] stop
  | pair : S [X,i] stop
  | block : S (X :: i :: Y :: w) stop
  | end3 : U w stop → S (X :: i :: X :: w) stop
  | retC : U w r → mid i r = c x → S (X :: i :: X :: w) (c (Y :: x))
  | retB : U w r → mid i r = b x → S x v → S (X :: i :: X :: w) (Z v)
inductive U : Digits → Result → Prop where
  | done : S w stop → U w stop
  | cross : S w (c x) → U w (c (Y :: x))
  | again : S w (b x) → S x v → U w (Z v)

end

abbrev DigitTotal := ∀ w, ∃ r, S w r

theorem prefixV (w) : Scan (I :: O :: bits w) (c (bits (V w))) := by
  induction w with
  | nil => exact .ten
  | cons i w ih =>
    cases i with
    | false => exact .read
    | true => exact .skip (.skip ih)

theorem Scan.three {w u} (p : Scan w (lift u)) (i : Bool) :
    Scan ((if i then id else (O :: ·)) w) (lift (mid i u)) := by
  cases i with
  | true => exact p
  | false =>
    change Scan (O :: w) (lift (Z u))
    rw [lift_Z]
    exact .z p

def ProvesS (w : Digits) (u : Result) := Scan (I :: bits w) (lift u)
def ProvesU (w : Digits) (u : Result) := Scan (I :: I :: I :: I :: bits w) (lift u)

theorem S.sound {w u} (p : S w u) : ProvesS w u := by
  induction p using S.rec (motive_2 := fun w u _ => ProvesU w u) with
  | empty => exact .one
  | front => exact .skip (.skip (prefixV _))
  | lone => exact .end3 .nil
  | @pair i =>
    cases i
    · exact .end3 (.z .two)
    · exact .end3 .two
  | @block i w =>
    cases i
    · exact .end3 (.z .halt)
    · exact .end3 .halt
  | @end3 w i _ ih =>
    cases i
    · exact .end3 (.z ih)
    · exact .end3 ih
  | @retC w r i x _ h ih =>
    have g := Scan.three ih i
    rw [h] at g
    cases i <;> exact .retC g
  | @retB w r i x v _ h _ ih jh =>
    have g := Scan.three ih i
    rw [h] at g
    unfold ProvesS
    rw [lift_Z]
    cases i <;> exact .retB g jh
  | done _ ih => exact .end3 ih
  | cross _ ih => exact .retC ih
  | again _ _ ih jh =>
    unfold ProvesU
    rw [lift_Z]
    exact .retB ih jh

end Decidability.M4N2.Few.F11
