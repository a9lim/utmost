import Decidability.M4N2.Few6.F20.Tape

/-!
# Termination of the scan and the returns on the blank right half

The call induction and the wall induction use different costs on the
same left word. The first includes the pending bits on the right. The
second gives a bonus of three to an even initial run.
-/

namespace Decidability.M4N2.Few6.F20

open Utmost Mode Exit

def Total (m : Mode) (w : Word) : Prop :=
  ∀ r, Settles (call m w r) ∨ ∃ q v, Reaches machine (call m w r) (back q v r) ∧ Bound m w q v

theorem Frame.total (a : Frame) (w)
    (ih : ∀ m v, fuel m v < fuel a.mode (a.word w) → Total m v) :
    Total a.mode (a.word w) := by
  intro r
  have p := a.start_step w r
  rcases ih f w (a.first_lt _) (a.stack r) with g | ⟨q,v,g,bnd⟩
  · exact .inl (Rank.reaches_of_reaches p g)
  have t := p.trans g
  cases q with
  | b => exact .inr ⟨_,_,t.trans (a.b_step _ _),a.b_bound bnd⟩
  | c => exact .inr ⟨_,_,t.trans (a.c_step _ _),a.c_bound bnd⟩
  | d =>
    rw [a.d_eq] at t
    rcases ih _ _ (a.retry_lt bnd) r with s | ⟨q,y,s,bd⟩
    · exact .inl (Rank.reaches_of_reaches t s)
    exact .inr ⟨q,y,t.trans s,a.retry_bound bnd bd⟩

theorem total (m w) : Total m w := by
  generalize he : fuel m w = n
  induction n using Nat.strongRecOn generalizing m w with
  | _ n prev =>
    have ih : ∀ a v, fuel a v < fuel m w → Total a v :=
      fun a v lt => prev (fuel a v) (he ▸ lt) a v rfl
    cases m with
    | j => exact Frame.wait01.total w ih
    | h => exact Frame.wait1.total w ih
    | f =>
      match w with
      | [] => exact fun _ => .inl ⟨2,rfl⟩
      | i :: w =>
        rcases bit i with rfl | rfl
        · match w with
          | [] => exact fun _ => .inl ⟨2,rfl⟩
          | k :: w =>
            rcases bit k with rfl | rfl
            · exact fun _ => .inl ⟨2,rfl⟩
            match w with
            | [] => exact fun r => .inr ⟨_,_,base_step r,Frame.base⟩
            | s :: w =>
              rcases bit s with rfl | rfl
              · exact fun r => .inr ⟨_,_,leaf_step w r,Frame.leaf w⟩
              exact Frame.yx.total w ih
        exact Frame.x.total w ih

theorem end_d (x) : Settles (back d x []) := by
  generalize e : wall x = n
  induction n using Nat.strongRecOn generalizing x with
  | _ n prev =>
    rcases total f (E x) [] with h | ⟨q,y,p,bd⟩
    · exact h
    apply Rank.reaches_of_reaches p
    cases q with
    | c | b => exact ⟨0,rfl⟩
    | d => exact prev (wall y) (e ▸ wall_lt bd) y rfl

theorem end_call (w) : Settles (call f w []) := by
  rcases total f w [] with h | ⟨q,y,p,_⟩
  · exact h
  apply Rank.reaches_of_reaches p
  cases q with
  | c | b => exact ⟨0,rfl⟩
  | d => exact end_d _

end Decidability.M4N2.Few6.F20
