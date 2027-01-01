import Utmost.Cell
import Decidability.M4N2.Crawlers.T17.Total

/-!
# Deciding T17 from every state and finite tape
-/

namespace Decidability.M4N2.Crawlers.T17

open Utmost Mode Tag Frame

variable {x y z u v w : Stack} {a b k : Mode} {q t : Tag} {l r : Word}

/-- With no right bits left, a return needs either a fresh frame
or a smaller cost. A leading n instead triggers the 16-step drift. -/
theorem frontier (seed : Seed l) (w) : Settles (start l R1 w []) := by
  generalize he : cost w = d
  induction d using Nat.strongRecOn generalizing w with
  | _ d prev =>
    rcases ready seed R1 w with f | ⟨q,x,g,e⟩
    · exact f []
    apply Rank.reaches_of_reaches (g [])
    by_cases h : q = bare
    · subst q
      exact endG _
    have go : Reaches machine (finish l q x []) (start l R1 x []) := by
      cases q with
      | bare => contradiction
      | one => exact lastI _
      | two => exact lastIO _
    apply Rank.reaches_of_reaches go
    match x with
    | [] => exact seed.b _
    | n :: z => exact Rank.reaches_of_reaches (nR _ [I]) ⟨0,rfl⟩
    | m :: z =>
      have lt := e.drop h ((by decide : ∀ i, next m i ≠ 0) (color z))
      exact prev _ (by omega : cost (m :: z) < d) _ rfl

theorem resume (seed : Seed l) (a w r)
    (ih : ∀ x s, List.length s < List.length r + 3 → Settles (G (stack x l) s)) :
    Settles (start l a w r) := by
  rcases ready seed a w with f | ⟨q,x,g,e⟩
  · exact f r
  apply Rank.reaches_of_reaches (g r)
  cases q with
  | bare => exact ih x r (by omega)
  | one => exact ih x (I :: r) (by simp)
  | two => exact ih x (I :: O :: r) (by simp)

theorem right (seed : Seed l) (w r) : Settles (G (stack w l) r) := by
  generalize he : List.length r = d
  induction d using Nat.strongRecOn generalizing w r with
  | _ d prev =>
    have ih (x s) (h : List.length s < List.length r) : Settles (G (stack x l) s) :=
      prev _ (he ▸ h) _ _ rfl
    match r with
    | [] => exact endG _
    | i :: r =>
      rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches (readO _ r) (ih (m :: w) r (by simp))
      match r with
      | [] => exact Rank.reaches_of_reaches (lastI _) (frontier seed w)
      | j :: r =>
        rcases bit j with rfl | rfl
        · match r with
          | [] => exact Rank.reaches_of_reaches (lastIO _) (frontier seed w)
          | k :: r =>
            rcases bit k with rfl | rfl
            · exact Rank.reaches_of_reaches (readIOO _ r) (resume seed R1 w r ih)
            exact Rank.reaches_of_reaches (readIOI _ r) (resume seed R0 w r ih)
        exact Rank.reaches_of_reaches (readII _ r) (ih (n :: w) r (by simp; omega))

theorem left (l) : Seed l := by
  induction l with
  | nil => exact ⟨fun _ => ⟨0,rfl⟩,fun _ => ⟨3,rfl⟩,fun _ => ⟨3,rfl⟩⟩
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · refine ⟨?_,ih.extra,?_⟩
      · exact fun r => Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih.a (I :: r))
      exact fun r => Rank.reaches_of_reaches ⟨4,by cases l <;> rfl⟩ (ih.a (I :: I :: r))
    refine ⟨?_,fun _ => ⟨1,rfl⟩,?_⟩
    · exact fun r => Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih.b (O :: r))
    exact fun r => Rank.reaches_of_reaches ⟨5,by cases r <;> rfl⟩ (right ih [m] r)

theorem atC (l r) : Settles (.running 2 (Tape.atR l r)) := by
  match r with
  | [] => exact Rank.reaches_of_reaches ⟨1,rfl⟩ ((left (O :: O :: l)).a [])
  | i :: r =>
    rcases bit i with rfl | rfl
    · match r with
      | [] => exact Rank.reaches_of_reaches ⟨1,rfl⟩ ((left (O :: O :: l)).a [])
      | j :: r => exact Rank.reaches_of_reaches ⟨1,rfl⟩ ((left (j :: O :: l)).a r)
    exact Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (right (left l) [] r)

theorem atD (l r) : Settles (D l r) := by
  induction l generalizing r with
  | nil => exact ⟨0,rfl⟩
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih (I :: r))
    exact Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (atC (O :: l) r)

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0,rfl⟩
  | .running q ⟨l,i,r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact (left (i :: l)).a r
    · exact (left (i :: l)).b r
    · exact atC l (i :: r)
    exact atD (i :: l) r

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine perpetual settles

theorem code_eq : machine.code = 3745612166 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 3745612166) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Crawlers.T17
