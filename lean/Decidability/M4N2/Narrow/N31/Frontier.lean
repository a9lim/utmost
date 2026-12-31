import Decidability.M4N2.Narrow.N31.Bounds
import Decidability.M4N2.Narrow.N31.Tape

/-!
# Termination at the left frontier of #31

On blank, D leaves a 1 and moves left to B. C leaves two 1s
in two steps. The scan on that pair always returns D. A return
in B already has a leading 1. Thus it suffices to induct on
the measure of the word after this 1.
-/

namespace Decidability.M4N2.Narrow.N31

open Utmost Phase Out

def Front (w : Word) : Prop := Settles (exit 1 [] w)

variable {w x : Word}

theorem Front.of_stop (p : Scan w stop) : Front w := p.sound []

theorem Front.of_b (p : Scan w (ret b x)) (h : Front x) : Front w :=
  Rank.reaches_of_reaches (p.sound []) h

theorem Front.of_d (p : Scan w (ret d x)) (h : Front (I :: x)) : Front w :=
  Rank.reaches_of_reaches (p.sound []) (Rank.reaches_of_reaches ⟨1, rfl⟩ h)

theorem Front.of_c (p : Scan w (ret c x)) (h : Front (I :: P x)) : Front w :=
  Rank.reaches_of_reaches (p.sound [])
    (Rank.reaches_of_reaches ⟨2, rfl⟩ (Front.of_d .pair h))

theorem front_one (w) : Front (I :: w) := by
  generalize he : measure w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    have ih := fun z (h : measure z < measure w) => prev _ (he ▸ h) z rfl
    match w with
    | [] => exact Front.of_stop .single
    | i :: w =>
      rcases bit i with rfl | rfl
      · obtain ⟨u, p⟩ := scans (O :: w)
        cases u with
        | stop => exact Front.of_stop (.end1 p)
        | ret q =>
          cases q with
          | c => exact Front.of_stop (.ic p)
          | b => exact Front.of_c (.ib p) (ih _ p.b_lt)
          | d => exact Front.of_d (.id p) (ih _ p.d_lt)
      · exact Front.of_d .pair (ih _ (pair_lt w))

theorem frontier (w) : Front w := by
  obtain ⟨u, p⟩ := scans w
  cases u with
  | stop => exact Front.of_stop p
  | ret q =>
    cases q with
    | b =>
      obtain ⟨_, rfl, _⟩ := p.b_head
      exact Front.of_b p (front_one _)
    | c => exact Front.of_c p (front_one _)
    | d => exact Front.of_d p (front_one _)

end Decidability.M4N2.Narrow.N31
