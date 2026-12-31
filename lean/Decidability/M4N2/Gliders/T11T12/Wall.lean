import Decidability.M4N2.Gliders.T11T12.Count
import Decidability.M4N2.Gliders.T11T12.Data
import Decidability.M4N2.Gliders.T11T12.Pass

/-!
# Deciding a visit to the right frontier

At count 15 there is always another return with the same count.
A smaller count drops at every return. The stopping set recognizes
a prefix of the left tape whose stack has count 15. The remaining
left tape is arbitrary and stays untouched.
-/

namespace Decidability.M4N2.Gliders.T11T12

open Utmost Letter Tag

def height := table.height

theorem height_eq (w) : height w =
    match next (pass w).1 with
    | none => 0
    | some v => Table.bump (height v) := by
  have h := Table.height_eq checked w
  cases e : (pass w).1 <;> rw [e] at h <;> exact h

theorem fourteen : height [s,s,u,u,u,s,u] = 14 := by decide +kernel

theorem wall_runs (d l) (k : Nat) (w) (h : height w = 15) :
    (run (machine d) k (wall w l)).isHalted = false := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    have a := height_eq w
    cases e : next (pass w).1 with
    | none => rw [e] at a; simp [h] at a
    | some v =>
      rw [e] at a
      have hv : height v = 15 := by
        change height w = Table.bump (height v) at a
        unfold Table.bump at a
        split at a
        · assumption
        split at a <;> omega
      obtain ⟨n, pos, step⟩ := pass_more d w l v e
      have y := ih v hv
      cases g : run (machine d) (k+1) (wall w l) with
      | running => rfl
      | halted =>
        rw [← step, ← run_add, show n + k = k + 1 + (n-1) by omega, run_add,
          g, run_halted] at y
        contradiction

/-- Both machines send the long-glider example C:111001111[0]
to the same infinite frontier stack. -/
theorem long_glider (d) :
    ¬ HaltsFrom (machine d) 2 ⟨[1,1,1,1,0,0,1,1,1],0,[]⟩ := by
  let w := [u,u,s,u,s,u,s,u,s,u]
  let l : Word := [0,0,1,0,0,0,1,0,0,0]
  have e : run (machine d) (if d then 628 else 710)
      (.running 2 ⟨[1,1,1,1,0,0,1,1,1],0,[]⟩) = wall w l := by
    cases d <;> decide +kernel
  have a : height w = 15 := by decide +kernel
  intro h
  have p := halts_of_halts_run (machine d) (if d then 628 else 710) _ h
  rw [e] at p
  obtain ⟨k, hk⟩ := p
  exact Bool.false_ne_true ((wall_runs d l k w a).symm.trans hk)

-- If both 0 and 010 match, the branch taking only 0 is
-- immediately followed by 1. Thus only one branch can continue.
def marker : Nat → Word → (Nat → Nat) → Bool
  | 0, _, f => f 0 == 15
  | n+1, l, f =>
    f 0 == 15 ||
    (match l with
     | 0 :: t => marker n t (f ∘ table.S)
     | _ => false) ||
    (match l with
     | 0 :: 1 :: 0 :: t => marker n t (f ∘ table.U)
     | _ => false)

theorem marker_sound {n l f} (e : marker n l f = true) :
    ∃ w r, l = attach w r ∧ f (table.read w) = 15 := by
  induction n generalizing l f with
  | zero => exact ⟨[], l, rfl, beq_iff_eq.mp e⟩
  | succ n ih =>
    rw [marker.eq_def] at e
    simp only [Bool.or_eq_true, beq_iff_eq] at e
    rcases e with (h | h) | h
    · exact ⟨[], l, rfl, h⟩
    · split at h
      · obtain ⟨w, r, rfl, g⟩ := ih h
        exact ⟨s :: w, r, rfl, g⟩
      contradiction
    split at h
    · obtain ⟨w, r, rfl, g⟩ := ih h
      exact ⟨u :: w, r, rfl, g⟩
    contradiction

theorem marker_complete (w r f n) (hn : (attach w r).length ≤ n)
    (e : f (table.read w) = (15 : Nat)) : marker n (attach w r) f = true := by
  induction w generalizing n f with
  | nil =>
    change f 0 = 15 at e
    cases n with
    | zero => exact beq_iff_eq.mpr e
    | succ n =>
      rw [marker.eq_def]
      simp only [Bool.or_eq_true, beq_iff_eq]
      exact .inl (.inl e)
  | cons i w ih =>
    cases n with
    | zero => cases i <;> exact False.elim (Nat.not_succ_le_zero _ hn)
    | succ n =>
      rw [marker.eq_def]
      simp only [Bool.or_eq_true]
      cases i with
      | s =>
        apply Or.inl ∘ Or.inr
        exact ih (f ∘ table.S) n (Nat.le_of_succ_le_succ hn) e
      | u =>
        apply Or.inr
        exact ih (f ∘ table.U) n (by
          have b : (attach w r).length + 2 ≤ n := Nat.le_of_succ_le_succ hn
          exact Nat.le_trans (Nat.le_add_right _ _) b) e

def drift : Word → Bool
  | 0 :: 1 :: _ => true
  | _ => false

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  q == 1 && ((t.head == O && t.left.isEmpty && drift t.right) ||
    (t.right == [O,I,O] && marker (t.left.length+1) (t.head :: t.left) table.label))

abbrev Settles (d k) := Rank.Reaches (machine d) (stopAt perpetual) k

theorem drift_runs (d) (k : Nat) (x) :
    (run (machine d) k (out b x [])).isHalted = false := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have h := ih (Y x)
    cases e : run (machine d) (k+1) (out b x []) with
    | running => rfl
    | halted =>
      rw [← show run (machine d) 6 (out b x []) = out b (Y x) [] from rfl, ← run_add,
        show 6 + k = k + 1 + 5 by omega, run_add, e, run_halted] at h
      contradiction

theorem perpetual_sound (d q t) (h : perpetual q t = true) : ¬ HaltsFrom (machine d) q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [perpetual, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rintro ⟨k, hk⟩
  apply Bool.false_ne_true
  refine Eq.trans (b := (run (machine d) k (.running q ⟨l,i,r⟩)).isHalted) ?_ hk
  symm
  rcases h with ⟨rfl, ⟨⟨rfl, rfl⟩, h⟩ | ⟨rfl, h⟩⟩
  · unfold drift at h
    split at h
    · exact drift_runs d k _
    contradiction
  obtain ⟨w, r, e, hw⟩ := marker_sound h
  have a := wall_runs d r k w hw
  unfold wall at a
  rw [← e] at a
  exact a

theorem wall_stop (d w l) (h : height w = 15) : Settles d (wall w l) := by
  refine ⟨0, ?_⟩
  have e := marker_complete w l table.label _ (Nat.le_refl _) h
  unfold wall
  cases t : attach w l with
  | nil => rfl
  | cons i v =>
    rw [t] at e
    change (perpetual 1 ⟨v,i,[O,I,O]⟩) = true
    exact (Bool.and_eq_true _ _).mpr ⟨rfl, (Bool.or_eq_true _ _).mpr
      (.inr ((Bool.and_eq_true _ _).mpr ⟨rfl, e⟩))⟩

theorem wall_total (d w l) :
    Settles d (wall w l) ∨ ∃ t y, Reaches (machine d) (wall w l) (out t (X y) l) := by
  generalize he : height w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    by_cases h : height w = 15
    · exact .inl (wall_stop d w l h)
    cases e : next (pass w).1 with
    | none => exact .inr (pass_exit d w l e)
    | some v =>
      have a := height_eq w
      rw [e] at a
      change height w = Table.bump (height v) at a
      have lt : height v < n := by
        unfold Table.bump at a
        split at a
        · omega
        split at a <;> omega
      obtain ⟨k, _, g⟩ := pass_more d w l v e
      have step : Reaches (machine d) (wall w l) (wall v l) := ⟨k,g⟩
      rcases prev _ lt v rfl with f | ⟨_, _, y⟩
      · exact .inl (Rank.reaches_of_reaches step f)
      exact .inr ⟨_, _, step.trans y⟩

end Decidability.M4N2.Gliders.T11T12
