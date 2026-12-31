import Decidability.M4N2.Few2.F16.Total

/-!
# Discharging both frontiers of #16

Read the remaining left word one symbol at a time. At the left end
a return in A is in the closed set. A return in B produces at most
one more B return, on a word beginning with a unit gap.
-/

namespace Decidability.M4N2.Few2.F16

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

inductive Return (f : Family) : Prop where
  | stop : Stops f → Return f
  | retA {x} : f ⟹ A x → Pos x → Return f
  | retB {x} : f ⟹ B x → Pos x → Return f

theorem zero_B (k x) : T (B (k :: x)) ⟹ supply (k+3) (G x) :=
  (T_B _).trans ((F_pad k _).supply 3)

theorem leftA (x) : Settles (A x []) := by
  have closed : ∀ i : Fin 2, machineClosed.nonhalt 0 0 0 i.val = true := by decide +kernel
  obtain ⟨_, hr, _, hd, _⟩ := machineClosed.wellFormed_spec 2 hwf
  exact ⟨0, closed ⟨_, machineClosed.classR_lt hr hd (O :: bits x)⟩⟩

theorem leftB_unit (x) : Settles (B (1 :: x) []) := by
  apply (T_B_one x).pre (l := [])
  cases scan x with
  | stop s => exact s.supply 4 []
  | back r p _ => exact ((r.supply 4).trans (supply_even 2 p)).pre (leftA _)

theorem supply_result (m x) (h : 2 ≤ m) : Stops (supply m (G x)) ∨
    (∃ y, supply m (G x) ⟹ A y ∧ Pos y) ∨ ∃ y, supply m (G x) ⟹ B (1 :: y) := by
  cases scan x with
  | stop s => exact .inl (s.supply m)
  | @back v r p _ =>
    right
    rcases Nat.lt_or_ge (m%2) 1 with l | l
    · obtain ⟨j, rfl⟩ : ∃ j, m = 2*j := ⟨m/2, by omega⟩
      exact .inl ⟨_, (r.supply _).trans (supply_even j p), p.pref j⟩
    · obtain ⟨j, rfl⟩ : ∃ j, m = 2*(j+1)+1 := ⟨m/2-1, by omega⟩
      exact .inr ⟨_, (r.supply _).trans (supply_odd (j+1) p)⟩

theorem leftB (k x) : Settles (B (k :: x) []) := by
  apply (zero_B k x).pre (l := [])
  rcases supply_result (k+3) x (by omega) with s | ⟨_, u, _⟩ | ⟨_, u⟩
  · exact s []
  · exact u.pre (leftA _)
  · exact u.pre (leftB_unit _)

theorem Return.one {f} (h : Return f) : Return (U f) := by
  cases h with
  | stop s => exact .stop s.U
  | retA r p => exact .retB (r.U.trans (U_A _)) p
  | retB r p => exact .retA (r.U.trans (U_B p)) ⟨0, _, rfl⟩

theorem Return.zero {f} (h : Return f) : Return (T f) := by
  cases h with
  | stop s => exact .stop s.T
  | retA r p =>
    obtain ⟨k, x, rfl⟩ := p
    exact .retA (r.T.trans (T_A _ _)) ⟨_, _, rfl⟩
  | retB r p =>
    obtain ⟨k, x, rfl⟩ := p
    have t := r.T.trans (zero_B _ _)
    rcases supply_result (k+1+3) x (by omega) with s | ⟨_, u, a⟩ | ⟨_, u⟩
    · exact .stop (t.stop s)
    · exact .retA (t.trans u) a
    · exact .retB (t.trans u) ⟨0, _, rfl⟩

theorem Return.settles {f} (h : Return f) (l) : Settles (f l) := by
  induction l generalizing f with
  | nil =>
    cases h with
    | stop s => exact s []
    | retA r _ => exact r.pre (leftA _)
    | retB r p =>
      obtain ⟨k, x, rfl⟩ := p
      exact r.pre (leftB _ _)
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact ih h.zero
    · exact ih h.one

theorem right : RightSettles := by
  intro l
  have r : Reaches machine (.running sC ⟨O :: l, O, []⟩) (A [1] l) :=
    ⟨4, by cases l <;> rfl⟩
  have h : Return (A [1]) := .retA (.refl _) ⟨0, _, rfl⟩
  exact Rank.reaches_of_reaches r (h.settles l)

theorem left : LeftSettles := by
  intro r
  obtain ⟨w, e⟩ := encode r
  apply settles_same (t := ⟨[], O, r⟩) (t' := ⟨[], O, bits w⟩) ⟨rfl, SameCells.refl _, e⟩
  cases w with
  | nil => exact (F_zero _).stop F_nil.U []
  | cons k x =>
    have u : F (O :: bits (k :: x)) ⟹ supply (k+1) (G x) :=
      (F_zero _).trans (F_pad k _).U
    apply u.pre (l := [])
    have h : Return (G x) := by
      cases scan x with
      | stop s => exact .stop s
      | back r p _ => exact .retA r p
    suffices ∀ m, Return (supply m (G x)) from (this _).settles []
    intro m
    induction m with
    | zero => exact h
    | succ _ ih => exact ih.one

def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check (exempt_settles right left))

theorem decided_table : MachineDecidedBy machine decider := decided_of_frontiers right left

/-- All starts of `0LA0LB_1RB0RC_0RD---_1LA1RA`. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 479115926) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Few2.F16
