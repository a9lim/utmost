import Decidability.M4N2.Few.F5.EastAcc

/-!
# The two ways a pass of #5 can prolong the block iteration

An output starting in Y cannot return. Runs of consecutive glide
steps have length at most two. This leaves only two kinds of
continuation, both producing a word Xz with z the result of a
particular pair of scans following a return in A.
-/

namespace Decidability.M4N2.Few.F5.East

open Utmost

open Utmost Letter Exit

inductive Live : Letters → Prop where
  | xxx : F w (a x) → F (X :: x) (b y) → F (X :: y) (a z) → Live z
  | xxy : F w (a x) → F (X :: x) (a y) → F (X :: X :: y) (a z) → Live z

variable {w y z : Letters} {t : Exit Letters}

theorem N.head (h : N t (b z)) (e : t = b w) : z = Y :: w := by
  subst t
  cases h
  rfl

theorem N.tail (h : N (a w) (b z)) : ∃ y, F (X :: w) (a y) ∧ z = X :: y := by
  generalize eq : b z = t at h
  cases h with
  | @again _ u f =>
    cases u with
    | b => cases eq
    | a y => cases eq; exact ⟨_, f, rfl⟩

theorem xxx_next (s : F w t) {u} (p : N t u) (q : N u (b z)) :
    (∃ w, z = Y :: w) ∨ ∃ y, z = X :: y ∧ Live y := by
  cases p with
  | pass => exact .inl ⟨_, q.head rfl⟩
  | @again _ v d =>
    cases v with
    | a => exact .inl ⟨_, q.head rfl⟩
    | b =>
      obtain ⟨_, e, rfl⟩ := q.tail
      exact .inr ⟨_, rfl, .xxx s d e⟩

theorem xxy_next (s : F w t) {u} (p : N t u) (q : N (m u) (b z)) :
    (∃ w, z = Y :: w) ∨ ∃ y, z = X :: y ∧ Live y := by
  cases p with
  | pass =>
    obtain ⟨_, e, _⟩ := q.tail
    cases e
  | @again _ v d =>
    cases v with
    | b => exact .inl ⟨_, q.head rfl⟩
    | a =>
      obtain ⟨_, e, rfl⟩ := q.tail
      exact .inr ⟨_, rfl, .xxy s d e⟩

theorem acc_y (w) : Acc Next (Y :: w) := .intro _ fun _ h => by cases h

theorem acc_xx (h : ∀ z, Live z → Acc Next (X :: z)) (w) : Acc Next (X :: X :: w) := by
  constructor
  intro z g
  have shape : (∃ w, z = Y :: w) ∨ ∃ y, z = X :: y ∧ Live y := by
    cases g with
    | xxx a b c => exact xxx_next a b c
    | xxy a b c => exact xxy_next a b c
  rcases shape with ⟨_, rfl⟩ | ⟨_, rfl, f⟩
  · exact acc_y _
  · exact h _ f

theorem G.leading (g : G w z) : ∃ v, z = X :: v := by
  cases g <;> exact ⟨_, rfl⟩

theorem acc_glide (h : ∀ w, Acc Next (X :: X :: w)) (g : G w z) : Acc Next z := by
  cases g with
  | more p =>
    obtain ⟨_, rfl⟩ := p.leading
    exact h _
  | last =>
    constructor
    intro x e
    cases e with
    | glide p =>
      cases p with
      | more a =>
        obtain ⟨_, rfl⟩ := a.leading
        exact h _

theorem all_of_live (h : ∀ z, Live z → Acc Next (X :: z)) (w) : Acc Next w := by
  match w with
  | [] | [X] => exact .intro _ fun _ g => by cases g
  | Y :: _ => exact acc_y _
  | X :: X :: _ => exact acc_xx h _
  | X :: Y :: _ =>
    constructor
    intro z g
    cases g with
    | glide p => exact acc_glide (acc_xx h) p

theorem code_decided_of_live (h : ∀ z, Live z → Acc Next (X :: z)) :
    MachineDecidedBy (TM.ofCode 4 2 3762747870) (decider (all_of_live h)) :=
  code_decided _

end Decidability.M4N2.Few.F5.East
