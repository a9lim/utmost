import Decidability.M4N2.Narrow.N38.Digits

/-!
# Exact reduction of #38 to three digits

The remaining words start with a string of A = 00 and B = 2,
then D = 001, then an arbitrary tail. A digit step is a pair
of real returns, guarded at the start by the drift test.
-/

namespace Decidability.M4N2.Narrow.N38

open Decidability.M4N2.Triples Decidability.M4N2.BDScan Variant Mode Utmost

inductive Normal : Digits → Prop where
  | start {x} : Normal (D x)
  | left {x} : Normal x → Normal (A x)
  | right {x} : Normal x → Normal (B x)

theorem normalAdd {x} (t) (h : Normal x) : Normal (addBlock t x) := by
  cases t with
  | go => exact h
  | high => exact .right h
  | low => exact .left h

theorem normal {x t y} (h : Read x t y) : Normal y := by
  induction h with
  | hit | emit => exact .start
  | wait _ ih => exact ih
  | one _ _ ih | call _ _ _ ih => exact normalAdd _ ih

def Step (y x : Digits) : Prop := glide swap (enc x) = false ∧ Read x go y

theorem embed {x y} (p : Step y x) : Jump (enc y) (enc x) :=
  ⟨p.1,liftRead p.2⟩

theorem step_sound {x y} (p : Step y x) :
    Reaches (machine swap) (out Tag.b (enc x) []) (out Tag.b (enc y) []) :=
  jump_sound (embed p)

theorem append {w t y} (h : W w t y) (v) : W (w ++ v) t (y ++ v) := by
  induction h with
  | hit => exact .hit
  | @one _ t _ _ ih => cases t <;> exact .one ih
  | wait _ ih => exact .wait ih
  | emit _ ih => exact .emit ih
  | @call _ _ t _ _ _ ih jh => cases t <;> exact .call ih jh

theorem pad {w} (h : glide swap w = false) : glide swap (w ++ [O]) = false := by
  unfold glide
  split
  · rename_i v _ e
    change w ++ [O] = key v at e
    match v with
    | [] =>
      have t := congrArg List.getLast? e
      rw [List.getLast?_concat] at t
      cases t
    | i :: v =>
      have t := congrArg List.dropLast e
      rw [List.dropLast_concat] at t
      rw [t] at h
      contradiction
  · rfl

theorem padded {x} (h : Acc Step x) : ∀ w, enc x = w ++ [O] → Acc Jump w := by
  induction h with
  | intro x _ ih =>
    intro w e
    constructor
    intro y p
    obtain ⟨z,g,q⟩ := read_of (append p.2 [O]) e
    exact ih _ ⟨by rw [e]; exact pad p.1,q⟩ y g

def DigitTermination := ∀ x, Normal x → Acc Step x

theorem allDigits (h : DigitTermination) (x) : Acc Step x :=
  .intro _ fun _ p => h _ (normal p.2)

theorem pull {w} (h : Acc Jump w) : ∀ x, enc x = w → Acc Step x := by
  induction h with
  | intro w _ ih =>
    intro x e
    subst w
    constructor
    exact fun _ p => ih _ (embed p) _ rfl

theorem remaining_iff : DigitTermination ↔ Remaining swap := by
  constructor
  · intro h
    apply clean_iff.mp
    intro w _ p
    obtain ⟨x,g⟩ := encode_clean _ p
    exact padded (allDigits h x) _ g
  exact fun h x _ => pull (accPair (h _)) x rfl

def deciderOfDigits (h : DigitTermination) := decider (remaining_iff.mp h)

theorem decided_of_digits (h : DigitTermination) :
    MachineDecidedBy (TM.ofCode 4 2 263038418) (deciderOfDigits h) :=
  decided38 _

end Decidability.M4N2.Narrow.N38
