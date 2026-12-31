import Decidability.M4N2.Narrow.N23.Total

/-!
# All starts of #23

At the blank left end a return `C (a w)` calls `G w`. On a live
return the next call has fewer blank pairs or strictly smaller weight.
Other returns at the left end settle or reach one of these. To get
there from an arbitrary return, induct on the remaining left word.

The two families exempt from the rank enter a scan or a return in at
most three steps.
-/

namespace Decidability.M4N2.Narrow.N23

open Utmost

theorem To.pre {f g : Family} (r : f ⟹ g) {l} (s : Settles (g l)) : Settles (f l) :=
  Rank.reaches_of_reaches (r l) s

theorem leftAblock (w : Word) : Settles (C (a w) []) := by
  suffices ∀ z m, ∀ w, zz w = z → (wt w).toNat = m → Settles (C (a w) []) from
    this _ _ w rfl rfl
  intro z
  induction z using Nat.strongRecOn with
  | _ z outer =>
    intro m
    induction m using Nat.strongRecOn with
    | _ m inner =>
      intro w hz hm
      apply (T_C (a w)).pre (l := [])
      rcases (report w).first with s | ⟨x, r, l, _⟩
      · exact s []
      apply r.pre (l := [])
      apply (T_B (a x)).pre (l := [])
      rcases l with lt | ⟨e, l⟩
      · exact outer _ (hz ▸ lt) _ x rfl rfl
      · have := (bounds x).wt_nonneg
        exact inner (wt x).toNat (by omega) x (e.trans hz) rfl

theorem leftBblock (w : Word) : Settles (C (b w) []) := by
  apply (T_C (b w)).pre (l := [])
  cases report w with
  | stop s => exact s.E_b []
  | c r _ _ _ => exact r.E_b_C.pre (leftAblock _)
  | back r _ _ => exact r.E_b_B.pre ((T_B _).pre (l := []) (leftAblock _))

theorem leftC (w : Word) : Settles (C w []) := by
  apply (T_C w).pre (l := [])
  cases (ready (zz w)).enter w (Nat.le_refl _) with
  | stop s => exact s []
  | back r _ => exact r.pre ((T_B _).pre (l := []) (leftAblock _))
  | long _ r _ => exact r.pre ((T_B _).pre (l := []) (leftBblock _))
  | turn r sh _ =>
    apply r.pre
    cases sh with
    | a _ => exact leftAblock _
    | b _ => exact leftBblock _

theorem Returns.settles {n : Nat} {f : Family} (h : Returns n f) (l : Word) : Settles (f l) := by
  induction l generalizing f with
  | nil =>
    cases h with
    | stop s => exact s []
    | retA r _ => exact r.pre (T_A _ [])
    | retB r _ => exact r.pre ((T_B _).pre (l := []) (leftC _))
    | retC r _ => exact r.pre (leftC _)
    | retD r _ => exact r.pre ((T_D _).pre (l := []) (T_A _ []))
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · cases h with
      | stop s => exact s _
      | retA r _ => exact r.pre (T_A _ l)
      | retB r k => exact ih (.retC (r.T.trans (T_B _)) k : Returns n (T f))
      | retD r k => exact ih (.retA (r.T.trans (T_D _)) k : Returns n (T f))
      | @retC w r k =>
        apply (r.T.trans (T_C _)).pre (l := l)
        cases (ready n).enter w k with
        | stop s => exact s _
        | back u m => exact ih (.retB u (by simpa using m))
        | long _ u m => exact ih (.retB u (by simpa using m))
        | turn u _ m => exact ih (.retC u m)
    · exact ih (h.one (ready n) (.refl (U f)))

theorem classR_lt (r : Word) : machineClosed.classR r < 7 := by
  obtain ⟨_, hr, _, hd, _⟩ := machineClosed.wellFormed_spec 2 hwf
  exact machineClosed.classR_lt hr hd r

theorem enterB (l r : Word) (e : machineClosed.classL l = 0) :
    Settles (.running 1 ⟨l, O, r⟩) := by
  have h := (ready (zz r)).scan r (Nat.le_refl _)
  cases l with
  | nil =>
    have u : Reaches machine (.running 1 ⟨[], O, r⟩) (F r [I]) := ⟨3, by cases r <;> rfl⟩
    exact Rank.reaches_of_reaches u (h.settles _)
  | cons i l =>
    have chk : ∀ (j : Fin 12) (i : Fin 2), machineClosed.dL j.val i.val = 0 →
        i = O := by decide +kernel
    have := chk ⟨_, classL_lt l⟩ i e
    subst i
    have u : Reaches machine (.running 1 ⟨O :: l, O, r⟩) (F r (I :: l)) :=
      ⟨3, by cases r <;> rfl⟩
    exact Rank.reaches_of_reaches u (h.settles _)

theorem enterD (l r : Word) (e : machineClosed.classL l = 11) :
    Settles (.running 3 ⟨l, O, r⟩) := by
  cases l with
  | nil => cases e
  | cons i l =>
    have chk : ∀ (j : Fin 12) (i : Fin 2), machineClosed.dL j.val i.val = 11 →
        i = I := by decide +kernel
    have := chk ⟨_, classL_lt l⟩ i e
    subst i
    have u : Reaches machine (.running 3 ⟨I :: l, O, r⟩) (B r l) := ⟨2, by cases l <;> rfl⟩
    have h : Returns (zz r) (B r) := .retB (.refl _) (Nat.le_refl _)
    exact Rank.reaches_of_reaches u (h.settles _)

theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  have chk : ∀ (i : Fin 12) (q : Fin 4) (s : Fin 2) (j : Fin 7),
      machineExempt i.val q.val s.val j.val = true →
      (q = 1 ∧ s = O ∧ i.val = 0) ∨ (q = 3 ∧ s = O ∧ i.val = 11) := by decide +kernel
  obtain ⟨l, s, r⟩ := t
  rw [Mitm.mark_inN] at h
  rcases chk ⟨_, classL_lt l⟩ q s ⟨_, classR_lt r⟩ h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
  · exact enterB l r e
  · exact enterD l r e

def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

theorem decided_table : MachineDecidedBy machine decider := machine_decided_of_exempt exempt_settles

/-- All starts of `---0LB_1LC1RD_1RD1LD_1LA0RB`. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 65312136) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Narrow.N23
