import Decidability.M4N2.Narrow.N23.Induction

/-!
# Scans below a fixed number of blank pairs

Given reports up to `n` pairs, classify scans with up to that many
pairs on the right. This will give reports at the next value when
a zero is followed by a blank. After the induction it also handles
the first scan from an arbitrary input.
-/

namespace Decidability.M4N2.Narrow.N23

def Ready (n : Nat) : Prop := ∀ w, zz w ≤ n → Report w

/-- An arbitrary return from F. -/
inductive Returns (n : Nat) (f : Family) : Prop where
  | stop : Stops f → Returns n f
  | retA {x} : f ⟹ A x → zz x ≤ n → Returns n f
  | retB {x} : f ⟹ B x → zz x ≤ n → Returns n f
  | retC {x} : f ⟹ C x → zz x ≤ n → Returns n f
  | retD {x} : f ⟹ D x → zz x ≤ n → Returns n f

/-- After crossing a pair, a return in B has a fixed prefix. -/
inductive Pair (n : Nat) (f : Family) : Prop where
  | stop : Stops f → Pair n f
  | retA {x} : f ⟹ A x → zz x ≤ n → Pair n f
  | retB {x} : f ⟹ B (a x) → zz x ≤ n → Pair n f
  | retC {x} : f ⟹ C x → zz x ≤ n → Pair n f

/-- Returns from H. In E (the wide case) B can also have the longer prefix. -/
inductive Exit (n : Nat) (wide : Bool) (f : Family) : Prop where
  | stop : Stops f → Exit n wide f
  | back {x} : f ⟹ B (a x) → zz x ≤ n → Exit n wide f
  | long {x} : wide = true → f ⟹ B (b x) → zz x ≤ n → Exit n wide f
  | turn {x} : f ⟹ C x → Shape x → zz x ≤ n → Exit n wide f

variable {n : Nat} {f g : Family} {w x : Word}

theorem Pair.returns (u : Pair n f) : Returns n f := by
  cases u with
  | stop s => exact .stop s
  | retA r l => exact .retA r l
  | retB r l => exact .retB r (by simpa using l)
  | retC r l => exact .retC r l

theorem Exit.pair (u : Exit n false f) : Pair n f := by
  cases u with
  | stop s => exact .stop s
  | back r l => exact .retB r l
  | long e => cases e
  | turn r _ l => exact .retC r l

theorem Ready.hReturn (h : Ready n) (r : f ⟹ H w) (l : zz w ≤ n) {wide} :
    Exit n wide f := by
  cases h w l with
  | stop s => exact .stop (r.stop s)
  | back u k _ => exact .back (r.trans u) (Nat.le_trans k.le l)
  | c u sh k _ => exact .turn (r.trans u) sh (Nat.le_trans k.le l)

theorem Ready.crossC (h : Ready n) (r : f ⟹ T (C w)) (sh : Shape w) (l : zz w ≤ n) :
    Exit n false f := by
  have v := r.trans (T_C _)
  cases sh with
  | a x =>
    rw [zz_a] at l
    rcases (h x l).first with s | ⟨y, u, k, _⟩
    · exact .stop (v.stop s)
    · exact .back (v.trans u) (Nat.le_trans k.le l)
  | b x =>
    rw [zz_b] at l
    cases h x l with
    | stop s => exact .stop (v.stop s.E_b)
    | back u k _ => exact .back (v.trans u.E_b_B) (by simpa using Nat.le_trans k.le l)
    | c u _ k _ => exact .turn (v.trans u.E_b_C) (.a _) (by simpa using Nat.le_trans k.le l)

theorem Exit.cross {wide} (u : Exit n wide g) (h : Ready n) (r : f ⟹ T g) : Exit n false f := by
  cases u with
  | stop s => exact .stop (r.stop s.T)
  | back v l => exact .turn (r.trans (v.T.trans (T_B _))) (.a _) (by simpa using l)
  | long _ v l => exact .turn (r.trans (v.T.trans (T_B _))) (.b _) (by simpa using l)
  | turn v sh l => exact h.crossC (r.trans v.T) sh l

theorem Returns.one (u : Returns n g) (h : Ready n) (r : f ⟹ U g) : Returns n f := by
  cases u with
  | stop s => exact .stop (r.stop s.U)
  | retA v l => exact .retB (r.trans (v.U.trans (U_A _))) (by simpa using l)
  | retB v l => exact .retB (r.trans (v.U.trans (U_B _))) (by simpa using l)
  | retC v l => exact .retD (r.trans (v.U.trans (U_C _))) l
  | retD v l => exact (h.hReturn (r.trans (v.U.trans (U_D _))) l).pair.returns

theorem Returns.pair (u : Returns n g) (h : Ready n) (r : f ⟹ R g) : Pair n f := by
  cases u with
  | stop s => exact .stop (r.stop s.R)
  | retA v l => exact .retC (r.trans (v.R.trans (R_A _))) (by simpa using l)
  | retB v l => exact .retC (r.trans (v.R.trans (R_B _))) (by simpa using l)
  | retC v l => exact .retA (r.trans (v.R.trans (R_C _))) l
  | retD v l =>
    have e : Exit n false (U g) := h.hReturn (v.U.trans (U_D _)) l
    exact (e.cross h r).pair

theorem Pair.exit (u : Pair n (P w)) (h : Ready n) : Exit n true (E w) := by
  cases u with
  | stop s => exact .stop s.U.U
  | retA v l => exact .back v.E_A l
  | retB v l => exact .long rfl ((v.U.trans (U_B _)).U.trans (U_B _)) l
  | retC v l => exact h.hReturn v.E_C l

theorem Ready.scan (h : Ready n) (w : Word) (l : zz w ≤ n) : Returns n (F w) := by
  match w with
  | [] => exact .stop F_nil
  | i :: v =>
    rcases bit i with rfl | rfl
    · exact (h.scan v (Nat.le_trans (zz_le _) l)).one h (F_zero _)
    · rw [zz_one] at l
      cases v with
      | nil => exact .retC F_last l
      | cons j v =>
        rcases bit j with rfl | rfl
        · exact .retC (F_turn _) (Nat.le_trans (zz_le _) l)
        · rw [zz_one] at l
          exact ((h.scan v l).pair h (F_pair _)).returns

theorem Ready.enter (h : Ready n) (w : Word) (l : zz w ≤ n) : Exit n true (E w) := by
  apply Pair.exit _ h
  cases w with
  | nil => exact .retC F_last l
  | cons i w =>
    rcases bit i with rfl | rfl
    · exact .retC (F_turn _) (Nat.le_trans (zz_le _) l)
    · rw [zz_one] at l
      exact (h.scan _ l).pair h (F_pair _)

end Decidability.M4N2.Narrow.N23
