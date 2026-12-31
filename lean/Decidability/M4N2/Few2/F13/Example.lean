import Decidability.M4N2.Few2.F13.Layers

/-!
# An embedded family with seven consecutive D returns

The block rules also run in the other direction. Each successful
derivation works in the machine with an arbitrary untouched suffix.
The test below checks seven restarts and a final B return.
-/

namespace Decidability.M4N2.Few2.F13.Requests

open Utmost

def encode : Blocks → Word → Word
  | [], r => r
  | .zero :: w, r => z (encode w r)
  | .ten :: w, r => p (encode w r)

theorem embed {w q x} (f : Pure w q x) (t) :
    Scan (encode w t) q (encode x t) := by
  induction f with
  | base => exact .base
  | push _ ih => exact .push ih
  | once _ ih => exact .once ih
  | twiceB _ _ ih jh => exact .twiceB ih jh
  | twiceD _ _ ih jh => exact .twiceD ih jh

abbrev wall (w t) := D (p (p (p (encode w t)))) []

theorem jump_reaches {w x} (g : Jump w x) (t) :
    Reaches machine (wall w t) (wall x t) := turn (embed g t) []

inductive Route : Nat → Blocks → Prop where
  | last : Pure (P (P w)) .b x → Route 0 w
  | again : Jump w x → Route n x → Route (n+1) w

theorem Route.chain {n w} (r : Route n w) : Chain n w := by
  induction r with
  | last => exact .nil
  | again a _ ih => exact .next a ih

theorem Route.exactly {n w} (r : Route n w) : ¬ Chain (n+1) w := by
  induction r with
  | last a =>
    intro c
    cases c with
    | next h _ => cases (det a h).1
  | again a _ ih =>
    intro c
    cases c with
    | next h t =>
      obtain ⟨_,rfl⟩ := det a h
      exact ih t

theorem Route.settles {n w} (r : Route n w) (t) : Settles (wall w t) := by
  induction r with
  | @last w x h =>
    exact Rank.reaches_of_reaches (turn (embed h t) []) (closed (p (encode x t)))
  | again a _ ih => exact Rank.reaches_of_reaches (jump_reaches a t) ih

def verify : Nat → Blocks → Bool
  | 0, w =>
    match check (weight w + 5) (P (P w)) with
    | some (.b,_) => true
    | _ => false
  | k+1, w =>
    match check (weight w + 5) (P (P w)) with
    | some (.d,x) => verify k x
    | _ => false

theorem verify_sound {n w} (h : verify n w = true) : Route n w := by
  induction n generalizing w with
  | zero =>
    unfold verify at h
    split at h
    · next g => exact .last (check_sound g)
    · cases h
  | succ n ih =>
    unfold verify at h
    split at h
    · next g => exact .again (check_sound g) (ih h)
    · cases h

def word : Blocks :=
  [.ten,.ten,.zero,.ten,.ten,.ten,.zero,.ten,.ten,.zero,.ten,.ten,.zero,.ten,
    .ten,.zero,.ten,.ten,.zero,.ten,.zero,.ten,.ten,.zero,.ten,.ten,.zero,.ten,
    .zero,.ten,.ten,.zero,.ten,.ten,.zero,.ten,.ten,.zero,.ten,.zero,.ten,.ten]

set_option maxHeartbeats 2400000 in
theorem seven : Route 7 word := verify_sound (by decide +kernel)

theorem weight_word : weight word = 70 := by rfl

theorem seven_settle (t) : Settles (wall word t) := seven.settles t

end Decidability.M4N2.Few2.F13.Requests
