import Decidability.M4N2.Few6.F19.Run

/-!
# Passing an arbitrary sequence of operations across Y⁺ X Y Y

J means apply F after adding Y. V means add Y after applying F.
On a positive run of Y followed by T = X Y Y, both operations
preserve a positive run followed by T. The remaining operations
on the suffix are again a finite list over J and V.
-/

namespace Decidability.M4N2.Few6.F19

open Decidability.M4N2.BDScan

inductive Op where
  | j | v

open Op

inductive Act : Op → Word → Option Word → Prop where
  | lead {w t} : Run (Y w) t → Act j w t
  | trail {w t} : Run w t → Act v w (t.map Y)

inductive Plan : List Op → Word → Option Word → Prop where
  | nil {w} : Plan [] w (some w)
  | stop {o p w} : Act o w none → Plan (o :: p) w none
  | more {o p w z t} : Act o w (some z) → Plan p z t → Plan (o :: p) w t

theorem once {o w t} (h : Plan [o] w t) : Act o w t := by
  cases h with
  | stop g => exact g
  | more g p => cases p; exact g

theorem splitPlan {p q w t} (h : Plan (p ++ q) w t) :
    (t = none ∧ Plan p w none) ∨ ∃ u, Plan p w (some u) ∧ Plan q u t := by
  induction p generalizing w with
  | nil => exact .inr ⟨_,.nil,h⟩
  | cons _ _ ih =>
    cases h with
    | stop g => exact .inl ⟨rfl,.stop g⟩
    | more g r =>
      rcases ih r with ⟨rfl,a⟩ | ⟨u,a,b⟩
      · exact .inl ⟨rfl,.more g a⟩
      exact .inr ⟨u,.more g a,b⟩

def height : Nat → Nat
  | 0 => 0
  | 1 | 2 => 1
  | _+3 => 2

theorem height_le (k) : height k ≤ k := by
  match k with
  | 0 | 1 | 2 => decide
  | k+3 => exact Nat.le_succ_of_le (Nat.le_add_left _ _)

theorem height_pos (k) : 0 < height (k+1) := by
  match k with
  | 0 | 1 => decide
  | _+2 => exact Nat.zero_lt_succ _

theorem height_add (k) : height (k+2) = height (height k) + 1 := by
  match k with
  | 0 | 1 | 2 | _+3 => rfl

def send : Nat → List Op
  | 0 => [j]
  | 1 => [v]
  | k+2 => send k ++ send (height k)
termination_by k => k
decreasing_by all_goals have := height_le k; omega

abbrev block (k) (w : Word) := ys k (T w)

theorem across (k) {w t} (h : Plan (send k) w t) :
    Run (Y (block k w)) (t.map (block (height k))) := by
  induction k using Nat.strongRecOn generalizing w t with
  | _ k ih =>
    match k with
    | 0 =>
      rw [send] at h
      cases once h with
      | lead g => exact .single 0 _ g
    | 1 =>
      rw [send] at h
      cases once h with
      | @trail _ z g =>
        cases z <;> exact .twice 0 _ _ (.odd 0 _) (.single 1 _ g)
    | k+2 =>
      rw [send] at h
      rw [height_add]
      rcases splitPlan h with ⟨rfl,a⟩ | ⟨u,a,b⟩
      · exact .abort 0 _ (ih k (by omega) a)
      have h₁ := ih k (by omega) a
      have h₂ := ih (height k) (by have := height_le k; omega) b
      cases t <;> exact .twice 0 _ _ h₁ h₂

def pass (o : Op) (n : Nat) : Nat × List Op := match o with
  | j => (height (n+1) - 1, send (n+1))
  | v => (height n, send n)

abbrev wall (n : Nat) (w : Word) := block (n+1) w

theorem pass_act (o n) {w t} (h : Plan (pass o n).2 w t) :
    Act o (wall n w) (t.map (wall (pass o n).1)) := by
  cases o with
  | j =>
    apply Act.lead
    unfold wall
    rw [show (pass j n).1 + 1 = height (n+1) by
      exact Nat.sub_add_cancel (height_pos n)]
    exact across _ h
  | v =>
    cases t <;> exact Act.trail (across n h)

def through : List Op → Nat → Nat × List Op
  | [], n => (n,[])
  | o :: p, n =>
    let (m,r) := pass o n
    let (k,s) := through p m
    (k,r ++ s)

theorem pass_plan (p n) {w t} (h : Plan (through p n).2 w t) :
    Plan p (wall n w) (t.map (wall (through p n).1)) := by
  induction p generalizing n w t with
  | nil =>
    change Plan [] _ _ at h
    cases h
    exact .nil
  | cons o p ih =>
    change Plan ((pass o n).2 ++ (through p (pass o n).1).2) _ _ at h
    rcases splitPlan h with ⟨rfl,a⟩ | ⟨u,a,b⟩
    · exact .stop (pass_act o n a)
    exact .more (pass_act o n a) (ih _ b)

end Decidability.M4N2.Few6.F19
