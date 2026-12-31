import Decidability.M4N2.GapScan.Scan

/-!
# Discharging the two frontiers for both tables

Read the remaining left word one symbol at a time. At the left end
a return in A is in the closed set. A return in B produces at most
one more B return, on a word beginning with a unit gap.
-/

namespace Decidability.M4N2.GapScan

open Utmost

theorem bit : ∀ i : Fin 2, i = O ∨ i = I := by decide

theorem encode (r : Word) : ∃ w, SameCells r (bits w) := by
  induction r with
  | nil => exact ⟨[], SameCells.refl _⟩
  | cons i r ih =>
    obtain ⟨w, e⟩ := ih
    rcases bit i with rfl | rfl
    · cases w with
      | nil => exact ⟨[], e.blank_cons⟩
      | cons k w =>
        refine ⟨(k+1) :: w, ?_⟩
        rw [bits, pad_succ]
        exact e.cons _
    · exact ⟨0 :: w, e.cons _⟩

variable {act : Action 4 2}

local infix:55 " ⟹ " => To act

/-- All the information needed about the individual machine's scan. -/
inductive Result (act : Action 4 2) (w : Gaps) : Prop where
  | stop : Stops act (G w) → Result act w
  | back {x} : To act (G w) (A x) → Pos x → Result act w

def Total (act : Action 4 2) : Prop := ∀ w, Result act w

inductive Return (act : Action 4 2) (f : Family) : Prop where
  | stop : Stops act f → Return act f
  | retA {x} : To act f (A x) → Pos x → Return act f
  | retB {x} : To act f (B x) → Pos x → Return act f

theorem zero_B (k x) : T (B (k :: x)) ⟹ supply (k+3) (G x) :=
  (T_B _).trans ((F_pad k _).supply 3)

theorem leftA (x) : Settles act (A x []) := by
  have closed : ∀ i : Fin 2, closedSet.nonhalt 0 0 0 i.val = true := by decide +kernel
  obtain ⟨_, hr, _, hd, _⟩ := closedSet.wellFormed_spec 2 formed
  exact ⟨0, closed ⟨_, closedSet.classR_lt hr hd (O :: bits x)⟩⟩

variable (scan : Total act)
include scan

theorem leftB_unit (x) : Settles act (B (1 :: x) []) := by
  apply (T_B_one x).pre (l := [])
  cases scan x with
  | stop s => exact s.supply 4 []
  | back r p => exact ((r.supply 4).trans (supply_even 2 p)).pre (leftA _)

theorem supply_result (m x) (h : 2 ≤ m) : Stops act (supply m (G x)) ∨
    (∃ y, supply m (G x) ⟹ A y ∧ Pos y) ∨ ∃ y, supply m (G x) ⟹ B (1 :: y) := by
  cases scan x with
  | stop s => exact .inl (s.supply m)
  | @back v r p =>
    right
    rcases Nat.lt_or_ge (m%2) 1 with l | l
    · obtain ⟨j, rfl⟩ : ∃ j, m = 2*j := ⟨m/2, by omega⟩
      exact .inl ⟨_, (r.supply _).trans (supply_even j p), p.pref j⟩
    · obtain ⟨j, rfl⟩ : ∃ j, m = 2*(j+1)+1 := ⟨m/2-1, by omega⟩
      exact .inr ⟨_, (r.supply _).trans (supply_odd (j+1) p)⟩

theorem leftB (k x) : Settles act (B (k :: x) []) := by
  apply (zero_B k x).pre (l := [])
  rcases supply_result scan (k+3) x (by omega) with s | ⟨_, u, _⟩ | ⟨_, u⟩
  · exact s []
  · exact u.pre (leftA _)
  · exact u.pre (leftB_unit scan _)

omit scan in
theorem Return.one {f} (h : Return act f) : Return act (U f) := by
  cases h with
  | stop s => exact .stop s.U
  | retA r p => exact .retB (r.U.trans (U_A _)) p
  | retB r p => exact .retA (r.U.trans (U_B p)) ⟨0, _, rfl⟩

theorem Return.zero {f} (h : Return act f) : Return act (T f) := by
  cases h with
  | stop s => exact .stop s.T
  | retA r p =>
    obtain ⟨k, x, rfl⟩ := p
    exact .retA (r.T.trans (T_A _ _)) ⟨_, _, rfl⟩
  | retB r p =>
    obtain ⟨k, x, rfl⟩ := p
    have t := r.T.trans (zero_B _ _)
    rcases supply_result scan (k+1+3) x (by omega) with s | ⟨_, u, a⟩ | ⟨_, u⟩
    · exact .stop (t.stop s)
    · exact .retA (t.trans u) a
    · exact .retB (t.trans u) ⟨0, _, rfl⟩

theorem Return.settles {f} (h : Return act f) (l) : Settles act (f l) := by
  induction l generalizing f with
  | nil =>
    cases h with
    | stop s => exact s []
    | retA r _ => exact r.pre (leftA _)
    | retB r p =>
      obtain ⟨k, x, rfl⟩ := p
      exact r.pre (leftB scan _ _)
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact ih (h.zero scan)
    · exact ih h.one

theorem right : ∀ l, Settles act (.running 2 ⟨O :: l, O, []⟩) := by
  intro l
  have r : Reaches (table act) (.running 2 ⟨O :: l, O, []⟩) (A [1] l) :=
    ⟨4, by cases l <;> rfl⟩
  have h : Return act (A [1]) := .retA (.refl _) ⟨0, _, rfl⟩
  exact Rank.reaches_of_reaches r (h.settles scan l)

theorem return_G (x) : Return act (G x) := by
  cases scan x with
  | stop s => exact .stop s
  | back r p => exact .retA r p

theorem stateB (t : Tape 2) : Settles act (.running 1 t) := by
  obtain ⟨l, i, r⟩ := t
  obtain ⟨w, e⟩ := encode r
  apply (Rank.reaches_settled_congr formed (table act)
    (c := .running 1 ⟨l, i, r⟩) (c' := .running 1 ⟨l, i, bits w⟩)
    ⟨rfl, rfl, SameCells.refl _, e⟩).2
  rcases bit i with rfl | rfl
  · cases w with
    | nil => exact (F_zero _).stop F_nil.U l
    | cons k x =>
      have u : F (O :: bits (k :: x)) ⟹ supply (k+1) (G x) :=
        (F_zero _).trans (F_pad k _).U
      apply u.pre (l := l)
      suffices ∀ m, Return act (supply m (G x)) from (this _).settles scan l
      intro m
      induction m with
      | zero => exact return_G scan _
      | succ _ ih => exact ih.one
  · exact (return_G scan w).settles scan l

theorem left : ∀ r, Settles act (.running 1 ⟨[], O, r⟩) := fun _ => stateB scan _

theorem stateA (t : Tape 2) : Settles act (.running 0 t) := by
  obtain ⟨l, i, r⟩ := t
  induction l generalizing i r with
  | nil =>
    rcases bit i with rfl | rfl
    · have closed : ∀ i : Fin 2, closedSet.nonhalt 0 0 0 i.val = true := by decide +kernel
      obtain ⟨_, hr, _, hd, _⟩ := closedSet.wellFormed_spec 2 formed
      exact ⟨0, closed ⟨_, closedSet.classR_lt hr hd r⟩⟩
    · exact Rank.reaches_of_reaches ⟨1, rfl⟩ (stateB scan ⟨[], O, O :: r⟩)
  | cons j l ih =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, rfl⟩ (ih j (O :: r))
    · exact Rank.reaches_of_reaches ⟨1, rfl⟩ (stateB scan ⟨l, j, O :: r⟩)

end Decidability.M4N2.GapScan
