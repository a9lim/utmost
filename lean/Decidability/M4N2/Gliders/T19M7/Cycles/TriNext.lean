import Decidability.M4N2.Gliders.T19M7.Cycles.TriLeast

/-!
# The trit map corresponding to the positive even part of B

One application leaves a single turn pending. Successive turns
are consumed only if the deeper computation has a finite answer.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

inductive Next : W → W → Prop where
 | one {x y : W} : PCall x (nextW y) → Next (i x) y
 | zero {x y z : W} : PCall x (exit y) → PCall y (nextW z) → Next (o x) z

theorem Next.trace (p : Next x y) : Along x 1 y := by
  cases p with
  | one g => exact Trace.positive g []
  | zero h g =>
    have t := (Trace.returned h (by simp) [O,O]).last (.tickN _ _)
    have f := Trace.positive g []
    cases f with
    | more m a =>
      cases m
      exact Trace.more (.zero _ _) (t.join a)

theorem Next.det (p : Next x y) (d : Next x z) : y=z :=
  p.trace.unique d.trace

theorem Next.le (p : Next x y) : width x ≤ width y+1 := by
  have t := Trace.path p.trace
  exact t.le

theorem Next.turn (p : Next x y) :
    PCall x v ↔ ∃ u, PCall y u ∧ v=turn u := by
  cases p with
  | one g => exact Block.follow g
  | zero h g =>
    exact (Short.throughZero h).trans (Block.follow g)

theorem nextI (g : Goes (callT x,[I]) (go (exit y),[])) :
    PCall x (nextW y) := by
  have d : Cross.Finish (i e) x [I] (exit y) :=
    g.sameResult.run_iff.mpr (Suffix.Run.nil _)
  obtain ⟨v,p,t⟩ := d
  have a := (Cross.bitI.mp t).det (.nil _)
  cases v <;> cases a
  exact p

theorem nextO (g : Goes (callT x,[O]) (go (exit y),[])) :
    ∃ z, PCall x (exit z) ∧ PCall z (nextW y) := by
  have d : Cross.Finish (i e) x [O] (exit y) :=
    g.sameResult.run_iff.mpr (Suffix.Run.nil _)
  obtain ⟨v,p,t⟩ := d
  obtain ⟨u,h,s⟩ := Cross.bitO.mp t
  have a := s.det (.nil _)
  cases h with
  | stay | skip => cases a
  | @work z r g =>
    cases r <;> cases a
    exact ⟨_,p,g⟩

theorem Along.split (p : Along x (k+1) y) : ∃ z, Next x z ∧ Along z k y := by
  unfold Along at p
  rw [bar_succ] at p
  generalize eq : (callT y,bar k ++ [I]) = f at p
  cases p with
  | same =>
    have h := (Prod.mk.inj eq).2
    simp at h
  | more d t =>
    cases eq
    cases d with
    | marker => cases t.finished
    | one =>
      obtain ⟨_,h,g⟩ := cut (w:=[I]) t
      exact ⟨_,.one (nextI h),Trace.dropTurn (p:=[]) g⟩
    | zero =>
      obtain ⟨_,h,g⟩ := cut (w:=[O]) t
      obtain ⟨_,r,a⟩ := nextO h
      exact ⟨_,.zero r a,Trace.dropTurn (p:=[]) g⟩

theorem along_iff (x y : W) (k : Nat) :
    Along x (k+1) y ↔ ∃ z, Next x z ∧ Along z k y := by
  constructor
  · exact Along.split
  · rintro ⟨_,a,p⟩
    rw [Nat.add_comm]
    exact a.trace.join p

theorem along_zero (x y : W) : Along x 0 y ↔ x=y := by
  constructor
  · intro p
    have d : Goes (callT x,[]) (callT y,[]) := p
    cases d.no_empty; rfl
  · rintro rfl; exact Trace.same _

theorem along_one (x y : W) : Along x 1 y ↔ Next x y := by
  rw [along_iff]
  simp only [along_zero,exists_eq_right]

theorem period_two (x : W) : Least (fun m => Repeat m x) 1 ↔
    ∃ y, Next x y ∧ Next y x ∧ x ≠ y := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨y,a,f⟩ := Along.split d
    exact ⟨_,a,(along_one _ _).mp f,by rintro rfl; exact h 0 (by decide) a.trace⟩
  · rintro ⟨_,f,g,h⟩
    refine ⟨f.trace.join g.trace,?_⟩
    intro j e t
    obtain rfl : j=0 := by omega
    exact h (((along_one _ _).mp t).det f)

def limited (m : Nat) : W → Option W
 | .i x =>
    match Dependency.limited m x with
    | nextW y => some y
    | _ => none
 | .o x =>
    match Dependency.limited m x with
    | exit y =>
      match Dependency.limited m y with
      | nextW z => some z
      | _ => none
    | _ => none
 | _ => none

theorem ok (h : limited m x=some y) : Next x y := by
  cases x with
  | e | t => contradiction
  | i x =>
    rw [limited] at h
    split at h <;> try contradiction
    rename_i g
    cases h
    exact .one (Dependency.ok g (by simp))
  | o x =>
    rw [limited] at h
    split at h <;> try contradiction
    rename_i g
    split at h <;> try contradiction
    rename_i f
    cases h
    exact .zero (Dependency.ok g (by simp)) (Dependency.ok f (by simp))

theorem enough (g : Next x y) (l : width y ≤ m) : limited m x = some y := by
  cases g with
  | one h => rw [limited,Dependency.enough h (by simp) l]
  | zero h f =>
    have t := call_score f (by simp)
    rw [score] at t
    simp only [limited,Dependency.enough (m:=m) h (by simp) (by rw [score]; omega),
      Dependency.enough f (by simp) l]

def toward (y : W) : Nat → W → Bool
 | 0, x => decide (x=y)
 | k+1, x =>
    match limited (width y+k) x with
    | none => false
    | some z => toward y k z

theorem toward_iff (x y : W) (k) : toward y k x = true ↔ Along x k y := by
  induction k generalizing x with
  | zero => rw [toward,along_zero,decide_eq_true_eq]
  | succ k ih =>
    rw [toward,along_iff]
    constructor
    · intro q
      split at q <;> try contradiction
      rename_i h
      exact ⟨_,ok h,(ih _).mp q⟩
    · rintro ⟨_,f,g⟩
      have l := (Trace.path g).le
      rw [bar_len] at l
      rw [enough f l]; exact (ih _).mpr g

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
