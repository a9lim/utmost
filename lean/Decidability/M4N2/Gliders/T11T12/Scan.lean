import Decidability.M4N2.Gliders.T11T12.Wall

/-!
# Scans before reaching the blank end

A J scan of w has budget |w|. A G scan has budget |w|+1. A B
return of 0x costs |x|+2, and a C return of 0x costs |x|+1.
Each pending cell adds a unit to the budget. The only fresh scan
on a return is a J on a word paying for itself from the budget
before adding the three cells of 010. The other possible outcome
is a visit to the frontier with a stack already on the tape.
-/

namespace Decidability.M4N2.Gliders.T11T12

open Utmost Letter Tag

abbrev Path := Word → Config 4 2

inductive Short (d : Bool) (k : Path) (n : Nat) : Prop where
  | endAt (w) (step : ∀ l, Reaches (machine d) (k l) (wall w l))
  | retB (x) (bound : x.length + 2 ≤ n)
      (step : ∀ l, Reaches (machine d) (k l) (out b (X x) l))
  | retC (x) (bound : x.length + 1 ≤ n)
      (step : ∀ l, Reaches (machine d) (k l) (out c (X x) l))

variable {d : Bool} {k f : Path} {n : Nat}

theorem Short.before (h : Short d k n) (step : ∀ l, Reaches (machine d) (f l) (k l)) :
    Short d f n := by
  cases h with
  | endAt w g => exact .endAt w (fun l => (step l).trans (g l))
  | retB x a g => exact .retB x a (fun l => (step l).trans (g l))
  | retC x a g => exact .retC x a (fun l => (step l).trans (g l))

theorem attach_append (v w : Stack) (l) :
    attach (v ++ w) l = attach v (attach w l) := by
  induction v with
  | nil => rfl
  | cons i v ih => cases i <;> simp only [List.cons_append, attach, ih]

theorem Short.zero (h : Short d k n) : Short d (fun l => k (X l)) (n+1) := by
  cases h with
  | endAt w g =>
    refine .endAt (w ++ [s]) (fun l => ?_)
    unfold wall
    rw [attach_append]
    exact g _
  | retB x a g =>
    exact .retC (I :: X x) (by simp [X]; omega)
      (fun l => (g _).trans (bS d _ _))
  | retC x a g => exact .retB x (by omega) (fun l => (g _).trans (cS d _ _))

theorem Short.block (h : Short d k n)
    (prev : ∀ w : Word, w.length ≤ n → Short d (J d w) w.length) :
    Short d (fun l => k (P l)) (n+3) := by
  cases h with
  | endAt w g =>
    refine .endAt (w ++ [u]) (fun l => ?_)
    unfold wall
    rw [attach_append]
    exact g _
  | retB x a g =>
    exact .retB (Y (X x)) (by simp [Y, X]; omega) (fun l => (g _).trans (bU d _ _))
  | retC x a g =>
    have e := (prev (X x) a).zero.zero.zero
    have r : Short d (fun l => J d (X x) (X (X (X l)))) (n+3) := by
      cases e with
      | endAt w b => exact .endAt w b
      | retB y h b => exact .retB y (by simp [X] at h; omega) b
      | retC y h b => exact .retC y (by simp [X] at h; omega) b
    exact r.before (fun l => (g _).trans (cU d _ _))

def Smaller (d : Bool) (n : Nat) :=
  (∀ w : Word, w.length < n → Short d (J d w) w.length) ∧
  (∀ w : Word, w.length + 1 < n → Short d (G w) (w.length+1))

theorem gScan (d w) (prev : Smaller d (w.length+1)) : Short d (G w) (w.length+1) := by
  match w with
  | [] => exact .endAt [] (fun l => ⟨3, by cases l <;> rfl⟩)
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact .retB w (by simp) (g0 d w)
    match w with
    | [] => exact .endAt [u] (fun _ => ⟨6, rfl⟩)
    | i :: w =>
      rcases bit i with rfl | rfl
      · match w with
        | [] => exact .endAt [u] (fun _ => ⟨6, rfl⟩)
        | i :: w =>
          rcases bit i with rfl | rfl
          · have h := (prev.2 w (by simp)).block
              (fun v e => prev.1 v (by simp; omega))
            exact h.before (g100 d w)
          have h := (prev.1 w (by simp <;> omega)).zero.block
            (fun v e => prev.1 v (by simp; omega))
          exact h.before (g101 d w)
      exact (prev.1 w (by simp <;> omega)).zero.zero.zero.before (g11 d w)

theorem jScan (d w) (prev : Smaller d w.length) : Short d (J d w) w.length := by
  match w with
  | [] =>
    refine .endAt [] (fun l => ?_)
    exact (j0 d [] l).trans ⟨3, by cases l <;> rfl⟩
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact (gScan d w prev).before (j0 d w)
    cases d with
    | true =>
      exact (prev.1 w (by simp <;> omega)).zero.before (fun l => ⟨1, by cases w <;> rfl⟩)
    | false =>
      match w with
      | [] => exact .endAt [s,s] (fun _ => ⟨6, rfl⟩)
      | i :: w =>
        rcases bit i with rfl | rfl
        · match w with
          | [] => exact .endAt [s,s] (fun _ => ⟨6, rfl⟩)
          | i :: w =>
            rcases bit i with rfl | rfl
            · exact (prev.2 w (by simp)).zero.zero.before
                (fun l => ⟨3, by cases w <;> rfl⟩)
            exact (prev.1 w (by simp <;> omega)).zero.zero.zero.before
              (fun l => ⟨3, by cases w <;> rfl⟩)
        exact .retC (I :: w) (by simp) (fun l => ⟨4, by cases l <;> rfl⟩)

theorem smaller (d n) : Smaller d n := by
  induction n with
  | zero => exact ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    constructor
    · intro w e
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with h | h
      · exact ih.1 _ h
      exact jScan d w (h.symm ▸ ih)
    intro w e
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with h | h
    · exact ih.2 _ h
    exact gScan d w (h.symm ▸ ih)

def Returns (d k l) := Settles d k ∨ ∃ t y, Reaches (machine d) k (out t (X y) l)

theorem Short.returns (h : Short d k n) (l) : Returns d (k l) l := by
  cases h with
  | endAt w g =>
    rcases wall_total d w l with e | ⟨t, x, e⟩
    · exact .inl (Rank.reaches_of_reaches (g l) e)
    exact .inr ⟨_, _, (g l).trans e⟩
  | retB _ _ g | retC _ _ g => exact .inr ⟨_, _, g l⟩

theorem atJ (d w l) : Returns d (J d w l) l :=
  (jScan d w (smaller _ _)).returns l

theorem atG (d w l) : Returns d (G w l) l :=
  (gScan d w (smaller _ _)).returns l

end Decidability.M4N2.Gliders.T11T12
